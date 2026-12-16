module

import Silmaril.SSA.MixedSafety.Thms
import Silmaril.SSA.MixedSafety.Counter.Thms

/-! Clients of the public API. The first heap satisfies the counter
precondition for every natural number. -/

open SSA SSA.RAV SSA.Nom SSA.RAV.Atomic.Counting Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

example (l : 𝔸) (k : ℕ) (V : RA.View 𝔸) :
    ¬ RPoolFaults (pool 𝔸 (IFam 𝔸) (sorts 𝔸))
      (St.init (Tree.forget (countRead l)), Views.init V) (ofHeap (Heap.single l (.num k))) := by
  apply countRead_not_faults (v := .num k) _ V
  simp [erase_ofHeap, Heap.single_val]

example (l : 𝔸) (V : RA.View 𝔸) :
    ¬ Nonempty (Beside (pool 𝔸 (IFam 𝔸) (sorts 𝔸))
      (ghostMach (sorts 𝔸) (Atomic.machC 𝔸 (IFam 𝔸)) logical (auxiliary 𝔸 (IFam 𝔸)))) :=
  no_beside_logical ((Std.modelD16 𝔸).restate (State 𝔸 (IFam 𝔸))) IFam.counter l V

-- The family accepting every resource satisfies decision 68. It
-- need not demand an empty cell map.
private def acceptsAll : Fam 𝔸 PUnit (State 𝔸 (IFam 𝔸)) where
  sat _ := Set.univ
  fs := ⟨∅, fun _ _ _ => Set.smul_set_univ⟩

example : NoCell (acceptsAll (𝔸 := 𝔸)) := fun _ _ _ _ => trivial

example (l : 𝔸) : ¬ HeapOnly (acceptsAll (𝔸 := 𝔸)) := by
  intro h
  have eq := h () (Heap.empty, FMap.single l (ACell.full IFam.counter 0)) trivial
  exact Finset.singleton_ne_empty l (congrArg FMap.dom eq)
