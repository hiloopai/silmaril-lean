module

import Silmaril.SSA.LiberalJoinCounterexample.Thms

/-! Independent clients of the standard SC realization of Neel Krishnaswami's
counterexample to the unguarded liberal join. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.LiberalJoinCounterexample.Clients

open Pool Nom SepAlg
open V2e3b0cdc.SC.Pool (LibJoin LibJoinOk)
open scoped Pointwise ProdAlg

attribute [local instance] resourceAlg

/-- Negations at two concrete observers on one fixed machine and interpretation. -/
theorem bothMarks :
    ¬ LibJoinOk (Std.modelD16 ℕ).Mt Std.Fml.sem (observer true) ∅ ∧
    ¬ LibJoinOk (Std.modelD16 ℕ).Mt Std.Fml.sem (observer false) ∅ :=
  ⟨not_libJoinOk true, not_libJoinOk false⟩

/-- The model and observer meet the additional hypotheses of the pool-step result,
including equivariance of formula semantics. The token naming law also holds. -/
theorem laws (mark : Bool) :
    NomSepAlg.W1 ℕ (Heap ℕ) ∧ M.Equivariant ∧ M.NoInvent ∧
    (∀ (π : FinPerm ℕ) (φ : Std.Fml ℕ) (p : Resource), p ∈ sem φ → π • p ∈ sem (π • φ)) ∧
    (observer mark).Named ∅ ∧ TokNamed sem :=
  ⟨Heap.w1, Ref.ModelD16.mt_equivariant Std.equivariantD16,
    Ref.ModelD16.mt_noInvent Std.noInventD16 Heap.w1, (Std.thrD16 ℕ).sem_smul,
    named mark, Std.tokNamed ℕ⟩

/-- The initial relation and both extra fields of the step case, all at the
same states and empty permanent set. The liberal system makes a real move. -/
theorem initial (mark : Bool) :
    LibJoin M sem (observer mark) ∅ 1 source target merged ∧
    (∃ s : Finset ℕ, s ⊆ source.1 ∧ ∅ ⊆ s ∧ Supports (↑s : Set ℕ) source.2.1 ∧
      Supports (↑s : Set ℕ) source.2.2.pool ∧ Supports (↑s : Set ℕ) source.2.2.env ∧
      Disjoint s source.2.2.free) ∧
    Disjoint source.2.2.priv (source.2.1.pool.dom ∪ source.2.1.out.dom) ∧
    (sys M sem (liberal mark)).move source mark successor :=
  ⟨related mark, freeX, privIds, source_move mark⟩

/-- Even the unmarked case has a genuine target step available. It publishes
the child's result, but it cannot match the stop under any renaming. -/
theorem unmarkedStep :
    ∃ w, (sys M sem (observer false)).step target w ∧ w.2.1.out.val 0 = some ((), emp) ∧
      ∀ π m, ¬ LibJoin M sem (observer false) ∅ π successor w m := by
  have h : (sys M sem (observer false)).step target
      (D ∪ ∅ ∪ supp whole.1, (merged.dropThr 0).putOut 0 () emp, some (0, 1)) :=
    EStep.mk fit_merged (.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)
  exact ⟨_, h, FMap.val_insert_self _ _ _, fun _ _ => no_matching_step false h⟩

/-- The orphan violates formula freshness and has an admitted payload that
loses a handle under stripping. The free set is empty. -/
theorem failedChecks :
    1 ∉ before.priv ∧ outside.th.val 1 = none ∧ whole.2.2.2.val 1 = some ⟨orphan 0⟩ ∧
    ¬ Disjoint (supp (𝔸 := ℕ) (orphan 0)) (before.priv ∪ before.free) ∧
    ∃ p ∈ sem (orphan 0), ¬ Disjoint p.2.1.dom before.priv ∧ SC.Pool.stripTok before.priv p ≠ p := by
  obtain ⟨hpriv, hname, hkey, hstrip⟩ := hidden_handle
  refine ⟨orphaned.1, orphaned.2.1, orphaned.2.2.2, ?_, handle 0, payload, ?_, hstrip⟩
  · exact fun h => Finset.disjoint_left.mp h hname (Finset.mem_union_left _ hpriv)
  · exact fun h => Finset.disjoint_left.mp h hkey hpriv

end SSA.LiberalJoinCounterexample.Clients
