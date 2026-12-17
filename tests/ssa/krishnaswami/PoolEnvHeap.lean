module

import Silmaril.SSA.KrishnaswamiPoolEnvHeap.Thms
import Silmaril.SSA.KrishnaswamiTokNamed.Thms
import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! Independent clients of Neel Krishnaswami's SC pool theorems at 773b1808.
Only the environment's heap changes. The pool, including its table, stays fixed. -/

namespace SSA.PoolEnvHeapClient

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {X : Type}
  {σ σ' : Cfg A (Std.asigD16 A) (Heap A) (Std.Fml A) X}
  {g g' z z' : Part A (Heap A) (Std.Fml A)}

/-- With both products defined, equal environment tokens suffice in both directions. -/
theorem same_tokens (eq : g'.2 = g.2) (j : BigJoin (σ.part g) σ.slots z)
    (j' : BigJoin (σ.part g') σ.slots z') :
    z'.2 = z.2 ∧ (FitsAt Std.Fml.sem σ g z ↔ FitsAt Std.Fml.sem σ g' z') :=
  ⟨Pool.prod_tok_env eq j j', fun h => h.env_heap eq j', fun h => h.env_heap eq.symm j⟩

/-- An inverse permutation gives the converse without fixing any stored pointer. -/
theorem fits_iff (π : FinPerm A) (fixDom : ∀ a ∈ g.1.dom, π a = a) :
    Fits Std.Fml.sem σ g ↔ Fits Std.Fml.sem σ (π • g.1, g.2) := by
  refine ⟨fun h => h.valSwap Heap.w1 Std.heap_valSwap π fixDom, ?_⟩
  rintro ⟨w, hw⟩
  have inv : ∀ a ∈ (π • g.1).dom, π⁻¹ a = a := by
    rw [Heap.smul_dom, FinPerm.map_eq_of_fixes fixDom]
    exact fun a ha => FinPerm.inv_apply_of_fixes (fixDom a ha)
  obtain ⟨u, hu, _⟩ := hw.valSwap Heap.w1 Std.heap_valSwap π⁻¹ inv
  rw [inv_smul_smul] at hu
  exact ⟨u, hu⟩

variable [Nominal A X] {E : Pool.Env A (Heap A) (Std.Fml A) X} {q : E.Q}
  {t : A} {D B N : Finset A}

/-- If a step makes no names, its replay needs no freshness premise on the new heap. -/
theorem no_allocation (sound : Sound (Std.machD16 A) Std.Fml.sem E (D, σ, q))
    (step : Step (Std.machD16 A) Std.Fml.sem σ (E.part q) t ∅ N σ')
    (eq : g'.2 = (E.part q).2) (j' : BigJoin (σ.part g') σ.slots z') :
    ∃ N', Step (Std.machD16 A) Std.Fml.sem σ g' t ∅ N' σ' := by
  refine step.env_heap Heap.w1 Std.localActD16 eq j' ?_ (Finset.disjoint_empty_left _)
  exact fun _ _ _ _ ht => ⟨not_thrFault_step (sound.thread ht).1, Finset.disjoint_empty_left _⟩

/-- At a sound, known state, scheduler freshness covers the action and old whole.
Only freshness for the renamed heap needs an additional check. -/
theorem standard_step [MulAction (FinPerm A) E.Q]
    (sound : Sound (Std.machD16 A) Std.Fml.sem E (D, σ, q)) (known : Known E D σ q)
    (step : Step (Std.machD16 A) Std.Fml.sem σ (E.part q) t B N σ') (fresh : Disjoint B D)
    (π : FinPerm A) (fixDom : ∀ a ∈ (E.part q).1.dom, π a = a)
    (fresh' : Disjoint B (supp (π • (E.part q).1))) :
    ∃ N' w, FitsAt Std.Fml.sem σ (π • (E.part q).1, (E.part q).2) w ∧
      Step (Std.machD16 A) Std.Fml.sem σ (π • (E.part q).1, (E.part q).2) t B N' σ' := by
  obtain ⟨w, fit⟩ := sound.here.fits
  refine step.valSwap Heap.w1 Std.localActD16 Std.heap_valSwap fit ?_
    (fresh.mono_right (known.supp_whole fit)) π fixDom fresh'
  intro k v κ p ht
  obtain ⟨safe, supported⟩ := sound.thread ht
  exact ⟨not_thrFault_step safe, fresh.mono_right (supp_subset
    (Machine.supports_arg (S' := thrSigF A (Std.Fml A) (Std.asigD16 A))
      (k := Sum.inl k) (v := v) (Tree.supports_node_act supported)))⟩

end SSA.PoolEnvHeapClient
