module

public import Silmaril.SSA.DataImplementation.Contracts.Defs

public section

namespace SSA.Ref.DataImplementation.Values.Proofs

open Nom Machine SepAlg ImplementationMaps
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W} {Z : Specs J} {D : EffAlg J}

private theorem open_step (m : ValidModel Z) {A B Γ a fr} (c : Call J A B) (v : Tm T .pure Γ A)
    (P : Assn J Γ) (Q : Assn J (B :: Γ)) (hc : c.Correct Z D fr v P Q a)
    (nb : c.IsCode → D.pred .nb a) (γ : J.env Γ) {h g w : W} (hp : h ∈ P.sat γ) (hj : Join h g w) :
    ∃ O, collapse J.M (c.tree (J.val v γ)) w = some O ∧ O.Nonempty ∧
      ∀ o ∈ O, ∃ N x u t, o = Res.mk N (x, t) ∧ Disjoint N (supp γ ∪ supp h ∪ supp g) ∧
        Join u g t ∧ u ∈ Q.sat (γ, x) ∧ supp (x, u) ⊆ supp γ ∪ supp h ∪ N ∧ (fr → supp x ⊆ N) := by
  let D₀ := supp (𝔸 := 𝔸) γ ∪ supp h
  let R (fr : Prop) : Set (J.ty B × W) := {q | q.2 ∈ Q.sat (γ, q.1) ∧ (fr → Disjoint (supp q.1) D₀)}
  have sr (b : Prop) : Supports (↑D₀ : Set 𝔸) (R b) := by
    refine supports_set fun π k q hq => ⟨?_, fun hf => disjoint_smul_of_fixes k (hq.2 hf)⟩
    have eg : π • γ = γ := smul_eq_of_fixes_supp fun n hn => k n (Finset.mem_union_left _ hn)
    have e := Q.smul_mem π _ _ hq.1
    change π • q.2 ∈ Q.sat (π • γ, π • q.1) at e
    rwa [eg] at e
  have both : J.M.TripleTotal (c.tree (J.val v γ)) (P.sat γ) (R fr) ∧
      J.M.Nb D₀ (c.tree (J.val v γ)) (P.sat γ) := by
    cases c with
    | keep f =>
      obtain ⟨k, y, rfl, rfl, _⟩ := hc
      have sub : supp (𝔸 := 𝔸) (J.val v γ) ∪ supp (J.val y γ) ⊆ D₀ :=
        (Finset.union_subset (supp_val v γ) (supp_val y γ)).trans Finset.subset_union_left
      have ht := holds_act m.noInvent m.w1 (m := .tot) (Z.sp f) (m.specs f)
        (ro := False) (det := False) False.elim False.elim (J.val v γ) (J.val y γ) sub
      refine ⟨⟨?_, ht.1.2⟩, ht.2.2.2 trivial⟩
      exact Triple.conseq (withGhost_equivariant m.equivariant) (sr (Z.fresh f)) (sr fr) ht.1.1 (fun _ p => p)
        (fun q hq => ⟨hq.1, fun hfr => hq.2 (k hfr)⟩)
    | code r =>
      have t := Der.sound m.equivariant m.noInvent m.w1 m.w2 m.specs m.axioms hc.2 γ
      have eq : (r.subst (argument v)).den γ = (Call.code r).tree (J.val v γ) := by
        rw [RTm.den_subst, argument_env]; rfl
      have post : (LTyR.arr B Q Fx.one).post γ = R fr := by
        ext q
        exact ⟨fun hq => ⟨hq, fun hf => (hc.1 hf).elim⟩, And.left⟩
      exact ⟨eq ▸ post ▸ t.1, eq ▸ (t.2 .nb (nb trivial)).1.monoD Finset.subset_union_left⟩
  -- Choose a representative avoiding the frame, then cancel the frame
  -- to identify the postcondition and nonblocking witnesses.
  obtain ⟨hf, hv, hs⟩ := both.2 h hp g w hj
  have hd := (both.1.2 h hp g w hj).1
  have ex := hv.resolve_left hd
  refine ⟨_, collapse_some.mpr ⟨⟨hf, hd, ex⟩, rfl⟩, ex, ?_⟩
  rintro o ⟨_, _, _, run, rfl⟩
  obtain ⟨N, x, t, run', eq, dis⟩ := run.exists_rep_disjoint (withGhost_equivariant m.equivariant)
    (D₀ ∪ supp g)
  obtain ⟨u, j, q⟩ := both.1.1.exits (sr fr) hp hj run' (by rwa [Finset.union_comm])
  have eh : D₀ ∪ supp h = D₀ := Finset.union_eq_left.mpr Finset.subset_union_right
  rw [eh] at hs
  obtain ⟨u', j', su⟩ := hs N x t run' dis
  rw [join_cancel j' j] at su
  refine ⟨N, x, u, t, eq, dis, j, q.1, su, fun hf n hn => ?_⟩
  rw [supp_prod] at su
  exact (Finset.mem_union.mp (su (Finset.mem_union_left _ hn))).resolve_left
    (Finset.disjoint_left.mp (q.2 hf) hn)

private theorem pair_support {A B : T.Ty} (a : J.ty A) (b : J.ty B) :
    supp (𝔸 := 𝔸) ((((), a), b) : J.env [B, A]) = supp a ∪ supp b := by
  have e : supp (𝔸 := 𝔸) () = ∅ := Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
  rw [supp_prod, supp_prod, e, Finset.empty_union]

variable (V : Values F I J) (C : Calls F J) (red : I.mach = V.machine C)

include red in
theorem spec_valid (m : ValidModel Z) {U : Specs I} {f : S.EOp} (hc : V.OpenContract C Z D U f) :
    (U.sp f).Valid (U.fresh f) := by
  intro a b h hp g w hj
  obtain ⟨x, rfl⟩ := (V.ty (S.esrc f)).surjective a
  obtain ⟨y, rfl⟩ := (V.ty (U.sp f).G).surjective b
  let γ : J.env (F.ctx [(U.sp f).G, S.esrc f]) := (((), x), y)
  obtain ⟨_, ok, nb⟩ := hc
  obtain ⟨O, step, ne, good⟩ := open_step m (C f) _ _ _ ok nb γ (by
    simp only [assn, Spec.preAt, input, Model.val, Model.var]; exact hp) hj
  have arg : J.val (F.value (input U f)) γ = x := by
    apply (V.ty (S.esrc f)).injective
    rw [V.val]; simp only [input, Model.val, Model.var]; rfl
  rw [arg] at step
  have names : supp (𝔸 := 𝔸) γ = supp x ∪ supp y := pair_support x y
  rw [names] at good
  let d := V.ty (S.etrg f)
  have hd := V.ty_smul (S.etrg f)
  refine ⟨onExit d hd '' O, ?_, (ne.image _).ne_empty, ?_⟩
  · rw [red]
    change collapse J.M (recode d ((C f).tree ((V.ty (S.esrc f)).symm (V.ty (S.esrc f) x)))) w = _
    rw [Equiv.symm_apply_apply, recode_collapse (M := J.M) _ _ hd
      (withGhost_equivariant m.equivariant), step]
    rfl
  · rintro _ ⟨o, ho, rfl⟩
    obtain ⟨N, z, u, t, rfl, dis, j, q, su, fresh⟩ := good o ho
    simp only [assn, Spec.postAt, input, Model.val, Model.var] at q
    refine ⟨N, d z, u, t, rfl, ?_, j, q, ?_, ?_⟩
    · simpa only [support _ (V.ty_smul _) x, support _ (V.ty_smul _) y] using dis
    · simpa only [supp_prod, support d hd z, support _ (V.ty_smul _) x,
        support _ (V.ty_smul _) y] using su
    · rwa [support d hd z]

end SSA.Ref.DataImplementation.Values.Proofs
