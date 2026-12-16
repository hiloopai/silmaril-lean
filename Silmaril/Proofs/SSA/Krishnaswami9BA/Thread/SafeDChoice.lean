module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.Flip.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDChoice.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

namespace Sched

variable (𝒮 : M.Sched)

omit [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_thrF_op_bind (k : S.R 𝒮.ch → Tree (thrSigF 𝔸 Fml S).R X) :
    Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) k =
      Tree.node (⟨.inl 𝒮.ch.kind, 𝒮.ch.arg⟩ : (thrSigF 𝔸 Fml S).Act) k := by
  have e1 := Tree.thrF_node (𝔸 := 𝔸) (Fml := Fml) (S := S) 𝒮.ch Tree.ret
  refine (congrArg (fun t => Tree.bind t k) e1).trans ((Tree.bind_node _ _ _).trans ?_)
  exact congrArg (Tree.node _) (funext fun b =>
    (congrArg (fun t => Tree.bind t k) (Tree.thrF_ret b)).trans (Tree.ret_bind _ _))

theorem proof_supports_thrF_bind {s : Set 𝔸} {k : S.R 𝒮.ch → Tree (thrSigF 𝔸 Fml S).R X}
    (hk : FunSupports s k) : Supports s (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) k) := by
  have h := Tree.supports_bind (Tree.thrF_supports (Fml := Fml) (s := s)
    (fun π _ => 𝒮.smul_op π)) hk
  rwa [Set.union_self] at h

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem proof_safeD_choice (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) (h : M.SafeDRev sem Q Sp D c p)
    (h' : M.SafeDRev sem Q Sp D c' p) :
    M.SafeDRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p := by
  have hsup := 𝒮.proof_supports_thrF_bind (𝒮.funSupports_pick h.supports h'.supports)
  rw [𝒮.proof_thrF_op_bind] at hsup ⊢
  refine safeD_baseRev hsup fun g w hj => ⟨?_, fun B b w' hst _ => ?_⟩
  · show M.step 𝒮.ch w ≠ none
    rw [𝒮.step_eq]
    exact Option.some_ne_none _
  · obtain ⟨O, hO, hmem, hsub, -⟩ := hst
    obtain ⟨rfl, rfl, hb⟩ := 𝒮.mem_inv hO hmem hsub
    refine ⟨p.1, hj, ?_⟩
    have hD : D ⊆ D ∪ supp w' ∪ supp (b, w') :=
      Finset.subset_union_left.trans Finset.subset_union_left
    rcases hb with rfl | rfl
    · rw [𝒮.pick_l]
      exact h.weaken hD hQ hSp
    · rw [𝒮.pick_r]
      exact h'.weaken hD hQ hSp

theorem proof_safeD_of_choice (hp : supp p.1 ⊆ D)
    (h : M.SafeDRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) p) :
    M.SafeDRev sem Q Sp D c p ∧ M.SafeDRev sem Q Sp D c' p := by
  rw [𝒮.proof_thrF_op_bind] at h
  obtain ⟨-, hst⟩ := h.unfold.base 𝒮.ch.kind 𝒮.ch.arg _ rfl emp p.1 (join_emp p.1)
  have key : ∀ b, b = 𝒮.l ∨ b = 𝒮.r → M.SafeDRev sem Q Sp D (𝒮.pick c c' b) p := by
    intro b hb
    have hmem : (Res.mk ∅ (b, p.1) : Res 𝔸 (S.R 𝒮.ch × W)) ∈
        {o | o = Res.mk ∅ (𝒮.l, p.1) ∨ o = Res.mk ∅ (𝒮.r, p.1)} := by
      rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨h', hj', hr⟩ := hst ∅ b p.1
      ⟨_, 𝒮.step_eq p.1, hmem, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      (Finset.disjoint_empty_left _)
    obtain rfl : h' = p.1 := join_func (join_emp h') hj'
    have e : D ∪ supp p.1 ∪ supp (b, p.1) = D := by
      rw [supp_prod, 𝒮.supp_res, Finset.empty_union, Finset.union_assoc, Finset.union_self,
        Finset.union_eq_left.2 hp]
    rw [e] at hr
    exact hr
  have hl := key 𝒮.l (Or.inl rfl)
  have hr := key 𝒮.r (Or.inr rfl)
  rw [𝒮.pick_l] at hl
  rw [𝒮.pick_r] at hr
  exact ⟨hl, hr⟩

theorem proof_safeD_flip (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    M.SafeDRev sem (fun _ => {y : S.R 𝒮.ch × Part 𝔸 W Fml | y.2 = p}) Sp D
      (Tree.thrF (Tree.op 𝒮.ch)) p := by
  have e : (Tree.thrF (Tree.op 𝒮.ch) : Tree (thrSigF 𝔸 Fml S).R (S.R 𝒮.ch)) =
      Tree.node (⟨.inl 𝒮.ch.kind, 𝒮.ch.arg⟩ : (thrSigF 𝔸 Fml S).Act) Tree.ret :=
    (Tree.thrF_node (𝔸 := 𝔸) (Fml := Fml) (S := S) 𝒮.ch Tree.ret).trans
      (congrArg (Tree.node _) (funext fun b => Tree.thrF_ret b))
  have hsup : Supports (↑D : Set 𝔸)
      (Tree.thrF (Tree.op 𝒮.ch) : Tree (thrSigF 𝔸 Fml S).R (S.R 𝒮.ch)) :=
    Tree.thrF_supports fun π _ => 𝒮.smul_op π
  rw [e] at hsup ⊢
  refine safeD_baseRev hsup fun g w hj => ⟨?_, fun B b w' hst _ => ?_⟩
  · show M.step 𝒮.ch w ≠ none
    rw [𝒮.step_eq]
    exact Option.some_ne_none _
  · obtain ⟨O, hO, hmem, hsub, -⟩ := hst
    obtain ⟨rfl, rfl, -⟩ := 𝒮.mem_inv hO hmem hsub
    have hb : supp (𝔸 := 𝔸) b ⊆ D ∪ supp w' ∪ supp (b, w') :=
      (Finset.subset_of_eq (𝒮.supp_res b)).trans (Finset.empty_subset _)
    exact ⟨p.1, hj, safeD_retRev (supports_ret_of_supp hb) rfl⟩

end Sched

end Machine

end SSA
