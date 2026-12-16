module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoop.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoop.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

variable {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {sd : Finset 𝔸}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

theorem proof_safeD_roundsRev (hcs : FunSupports (↑sd : Set 𝔸) c)
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (Tree.rounds c n a) p := by
  induction n generalizing D a p with
  | zero => exact Machine.safeD_retRev (Machine.supports_ret_inr.2 ha) hm
  | succ n ih =>
    refine Machine.SafeDRev.bind (funSupports_round (funSupports_rounds hcs n)) hsd
      (hc D a p hsd ha hm) fun D' x p' hD hx hxm => ?_
    cases x with
    | inl y => exact Machine.safeD_retRev hx trivial
    | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hx) hxm

theorem LeRev.proof_rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.rounds c n a) (Tree.rounds c' n a) p := by
  have huniv : ∀ {b : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸}
      {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml},
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D t p →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D t p :=
    fun h => h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)
  induction n generalizing D a p with
  | zero => exact LeSRev.refl (Machine.safeD_retRev (Machine.supports_ret_inr.2 ha) trivial)
  | succ n ih =>
    have hd := funSupports_round (funSupports_rounds hcs n)
    have hd' := funSupports_round (funSupports_rounds hcs' n)
    -- the rest of a round is safe
    have hk : ∀ D' (x : Y ⊕ A) p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
        (x, p') ∈ sumPost Set.univ (J D') →
        M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D'
          (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n) x) p' := by
      intro D' x p' hD hx hxm
      cases x with
      | inl y => exact Machine.safeD_retRev hx trivial
      | inr a' =>
        exact huniv (b := c) (proof_safeD_roundsRev hcs hc n (hsd.trans hD)
          (Machine.supports_ret_inr.1 hx) hxm)
    -- the first round
    have h1 : LeRev M sem D
        (Tree.bind (c a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n)))
        (Tree.bind (c' a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n))) p :=
      LeRev.bind_left hW hM hE hI hsem hd hsd (hle D a p hsd ha hm)
        (Machine.SafeDRev.bind hd hsd (hc D a p hsd ha hm) hk)
        (Machine.SafeDRev.bind hd hsd (hc' D a p hsd ha hm) hk)
    -- the other rounds
    have h2 : LeRev M sem D
        (Tree.bind (c' a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c n)))
        (Tree.bind (c' a) (Sum.elim (fun y => Tree.ret (Sum.inl y)) (Tree.rounds c' n))) p := by
      refine LeSRev.bind_right hW hM hE hI hsem
        (Q := fun D => sumPost Set.univ (J D)) (fun D₁ D₂ h e he => ?_)
        (fun _ _ _ => subset_rfl) hd hd' hsd (hc' D a p hsd ha hm) fun D' z p' hD hz hzm => ?_
      · obtain ⟨x, p'⟩ := e
        cases x with
        | inl y => exact trivial
        | inr a' => exact hJ D₁ D₂ h he
      · cases z with
        | inl y => exact LeSRev.refl (Machine.safeD_retRev hz trivial)
        | inr a' => exact ih (hsd.trans hD) (Machine.supports_ret_inr.1 hz) hzm
    exact h1.trans h2

theorem LeRev.proof_dagger_rounds (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c a) (c' a) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.dagger c a)
      (Tree.bind (Tree.rounds c' n a) (Sum.elim Tree.ret (Tree.dagger c))) p := by
  have hres : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c)) := hcs.resume
  -- the loop is safe at each part of the invariant
  have hloop : ∀ D' (x : Y ⊕ A) p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) →
      (x, p') ∈ sumPost Set.univ (J D') →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D' (Sum.elim Tree.ret (Tree.dagger c) x) p' := by
    intro D' x p' hD hx hxm
    cases x with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.1 hx) trivial
    | inr a' =>
      exact Machine.SafeDRev.dagger hcs (Q := fun _ => Set.univ) hc (hsd.trans hD)
        (Machine.supports_ret_inr.1 hx) hxm
  rw [Tree.dagger_rounds c n a]
  exact LeRev.bind_left hW hM hE hI hsem hres hsd
    (LeRev.proof_rounds hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hsd ha hm)
    (Machine.SafeDRev.bind hres hsd (proof_safeD_roundsRev hcs hc n hsd ha hm) hloop)
    (Machine.SafeDRev.bind hres hsd (proof_safeD_roundsRev hcs' hc' n hsd ha hm) hloop)

end Pool

end SSA
