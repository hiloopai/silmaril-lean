module

public import Silmaril.SSA.HeapLocal.Restriction.Thms
public import Silmaril.SSA.HeapSlice.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms

/-! # Outcomes in Neel Krishnaswami's heap slice, §4.1 and §4.5 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Every public cell of the final footprint must already belong to the initial heap.
In partial mode every fibre also has one undefined outcome. -/
inductive Outcome (b : Bool) (X : Obj A) (h : Heap A) : Out A X → Prop
  | success (B : Finset A) (x : X) : (X.fp x).dom \ B ⊆ h.dom → Outcome b X h (Out.ok B x)
  | failure : b = true → Outcome b X h Out.fail

/-- A computation carries its own initial heap. -/
@[ext] structure Local (b : Bool) (X : Obj A) where
  heap : Heap A
  run : Out A X
  valid : Outcome b X heap run

theorem dom_support (X : Obj A) (x : X) : (X.fp x).dom ⊆ supp (𝔸 := A) x :=
  (Heap.dom_subset_supp _).trans (fp_support x)

end Silmaril.SSA.HeapLocal
