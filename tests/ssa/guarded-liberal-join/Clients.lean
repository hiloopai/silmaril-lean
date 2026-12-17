module

import Silmaril.SSA.GuardedLiberalJoin.Detach.Thms

/-! Independent clients of the guarded branches of Neel Krishnaswami's S5 proposal.
See NOTICES/KrishnaswamiSSA. -/

namespace SSA.GuardedLiberalJoin.Clients

open Pool Nom SepAlg
open LiberalJoinCounterexample (M S D Resource orphan resourceAlg)
open Detach
open scoped ProdAlg Pointwise
attribute [local instance] resourceAlg

/-- All the hypotheses in the proposed statement, on a single interpretation. -/
theorem laws :
    NomSepAlg.W1 ℕ (Heap ℕ) ∧ M.Equivariant ∧ M.NoInvent ∧
    (∀ (π : FinPerm ℕ) (φ : Std.Fml ℕ) (p : Resource), p ∈ interp φ → π • p ∈ interp (π • φ)) ∧
    env.Named ∅ ∧ TokNamed interp ∧ emp ∈ interp (orphan 0) :=
  ⟨Heap.w1, Ref.ModelD16.mt_equivariant Std.equivariantD16,
    Ref.ModelD16.mt_noInvent Std.noInventD16 Heap.w1, interp_smul, named, tokNamed, rfl⟩

theorem step_failure :
    Guarded M interp env ∅ (Fresh {0}) 1 (before {0} false) (target false) (cfg false) ∧
    (sys M interp liberal).step (before {0} false) (after {0} false) ∧
    ∀ π u m, ¬ Guarded M interp env ∅ (Fresh {0}) π (after {0} false) u m :=
  ⟨initial (by simp [D]) (by decide) false _, detaches_step (by decide), not_fresh false⟩

theorem move_failure (F : env.Q → Prop) :
    Guarded M interp env ∅ (Fresh {0}) 1 (before {0} true) (target true) (cfg true) ∧
    (sys M interp (SC.Pool.Env.liberal M interp env F)).move (before {0} true) true (after {0} true) ∧
    ∀ π u m, ¬ Guarded M interp env ∅ (Fresh {0}) π (after {0} true) u m :=
  ⟨initial (by simp [D]) (by decide) true _, inherited_move F (detaches_move (by decide)), not_fresh true⟩

/-- The same transitions are matched with the semantic guard, even at P = {0}. -/
theorem matched_step {P : Finset ℕ} (pd : P ⊆ D) (hp : 1 ∉ P) :
    ∃ π u m, (sys M interp env).step (target false) u ∧
      Guarded M interp env ∅ (ReflectsEmpty interp P) π (after P false) u m :=
  step_reflectsEmpty laws.1 laws.2.1 laws.2.2.1 interp_smul named
    (initial pd hp false _) (detaches_step hp)

theorem matched_move {P : Finset ℕ} (pd : P ⊆ D) (hp : 1 ∉ P) :
    ∃ π u m, (sys M interp env).move (target true) true u ∧
      Guarded M interp env ∅ (ReflectsEmpty interp P) π (after P true) u m :=
  inherited_reflectsEmpty interp_smul named (initial pd hp true _) (detaches_move hp)

/-- Both choices give real one-transition paths from plain liberal starts at P empty.
Each target also reaches a state related to the respective endpoint. -/
theorem reachable (b : Bool) :
    (sys M interp liberal).Reach (D, cfg b, SC.Pool.LibSt.start S Unit (env.part (q b)) (q b))
      (after ∅ b) ∧
    ∃ π u m, (sys M interp env).Reach (target b) u ∧
      Guarded M interp env ∅ (ReflectsEmpty interp ∅) π (after ∅ b) u m := by
  cases b
  · obtain ⟨π, u, m, st, hr⟩ := matched_step (Finset.empty_subset _) (by simp)
    exact ⟨Sys.Reach.step (detaches_step (by simp)), π, u, m, Sys.Reach.step st, hr⟩
  · obtain ⟨π, u, m, mv, hr⟩ := matched_move (Finset.empty_subset _) (by simp)
    exact ⟨Sys.Reach.move (inherited_move _ (detaches_move (by simp))), π, u, m, Sys.Reach.move mv, hr⟩

/-- Under standard semantics the earlier hidden-handle stop fails even the weaker guard. -/
theorem earlier_excluded : ¬ ReflectsEmpty LiberalJoinCounterexample.sem {0} (orphan 0) := by
  intro h
  have eq : SC.Pool.stripTok {0} (LiberalJoinCounterexample.handle 0) = emp := by
    have remove {α : Type} (f : FMap ℕ α) (hf : f.dom ⊆ {0}) : f.without {0} = FMap.empty := by
      apply FMap.ext_val; funext a
      exact FMap.not_mem_dom_iff.mp (by simp [FMap.without, Finset.sdiff_eq_empty_iff_subset.mpr hf])
    unfold SC.Pool.stripTok LiberalJoinCounterexample.handle hdl
    simp only [remove (FMap.single 0 _) subset_rfl, remove FMap.empty (Finset.empty_subset _)]
    rfl
  exact LiberalJoinCounterexample.hidden_handle.2.2.2 (eq.trans (h _ LiberalJoinCounterexample.payload eq).symm)

/-- The exception for empty-only formulas preserves the relation with the
same private name and the same source endpoints as the negative tests. -/
theorem exception_step :
    ∃ π u m, (sys M interp env).step (target false) u ∧
      Guarded M interp env ∅ (FreshOrEmpty interp {0}) π (after {0} false) u m := by
  have sim := step_freshOrEmpty laws.1 laws.2.1 laws.2.2.1 interp_smul named
    (initial (P := {0}) (by simp [D]) (by decide) false _) step_failure.2.1
  simpa only [after, inner, SC.Pool.LibSt.start, Finset.union_empty] using sim

theorem exception_move :
    ∃ π u m, (sys M interp env).move (target true) true u ∧
      Guarded M interp env ∅ (FreshOrEmpty interp {0}) π (after {0} true) u m := by
  have sim := inherited_freshOrEmpty interp_smul named tokNamed
    (initial (P := {0}) (by simp [D]) (by decide) true _) (detaches_move (by decide))
  simpa only [after, inner, SC.Pool.LibSt.start, Finset.union_empty] using sim

/-- Compose the two rules. After the marked detach the orphan is live and
the child returns. Both intermediate systems take the stated transitions. -/
theorem detach_then_return {P : Finset ℕ} (pd : P ⊆ D) (hp : 1 ∉ P) :
    ∃ v u₁ π u₂ m, (sys M interp liberal).move (before P true) true (after P true) ∧
      (sys M interp liberal).step (after P true) v ∧ v.2.1.out.val 1 = some ((), emp) ∧
      (sys M interp env).move (target true) true u₁ ∧ (sys M interp env).step u₁ u₂ ∧
      Guarded M interp env ∅ (ReflectsEmpty interp P) π v u₂ m := by
  obtain ⟨_, u₁, _, mv, mid⟩ := matched_move pd hp
  obtain ⟨z, fit⟩ := mid.rel.base.fitS
  let v : Source S env := (D ∪ ∅ ∪ supp z.1, ((nextCfg true).dropThr 1).putOut 1 () emp, inner P false)
  have st : (sys M interp liberal).step (after P true) v :=
    EStep.mk fit (.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)
  obtain ⟨π, u₂, m, tgt, rel⟩ := step_reflectsEmpty laws.1 laws.2.1 laws.2.2.1 interp_smul named mid st
  exact ⟨v, u₁, π, u₂, m, inherited_move _ (detaches_move hp), st, FMap.val_insert_self _ _ _, mv, tgt, rel⟩

end SSA.GuardedLiberalJoin.Clients
