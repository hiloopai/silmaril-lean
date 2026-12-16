module

public import Silmaril.SSA.HeapLocal.Allocation.Defs

import Silmaril.Proofs.SSA.HeapLocal.Allocation

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {b : Bool}

theorem cell_eq (v : Val A) {l m : A} (hl : l ∉ supp v) (hm : m ∉ supp v) :
    cell A b v l = cell A b v m :=
  Proofs.cell_eq v hl hm

theorem newCell_eq (v : Val A) {l : A} (h : l ∉ supp v) : newCell A b v = cell A b v l :=
  Proofs.newCell_eq v h

theorem newCell_smul (π : FinPerm A) (v : Val A) : newCell A b (π • v) = π • newCell A b v :=
  Proofs.newCell_smul π v

/-- There is no deterministic, finitely supported choice of an unused address on every heap. -/
theorem no_raw_allocator (f : Heap A → A) (h : FsFun A f) : ∃ w, f w ∈ w.dom :=
  Proofs.no_raw_allocator f h

noncomputable def alloc (A : Type) [DecidableEq A] [Infinite A] (b : Bool) :
    Hom (Values A) (T b (pts A)) :=
  ⟨newCell A b, newCell_smul, fun _ => rfl⟩

/-- The global allocator returns just the address of the new private cell. -/
def address (A : Type) [DecidableEq A] [Infinite A] : StateK A (pts A) A :=
  ⟨fun p => Out.ok ∅ (p.1, p.2.1), FsFun.of_equivariant (by intro π p; simp; rfl)⟩

noncomputable def allocGlobal (v : Val A) : Global A A :=
  (realise (alloc A false v)).bind (address A)

theorem allocGlobal_at (v : Val A) (w : Heap A) (l : A) (hw : l ∉ supp w) (hv : l ∉ supp v) :
    (allocGlobal v).val w = Out.ok {l} (w.set l v, l) :=
  Proofs.alloc_at v w l hw hv

/-- A limitation of strengthening the relational unit law to global equality. -/
theorem canonical_unit_ne (b : Bool) {X : Obj A} (x : X) (h : (X.fp x).dom.Nonempty) :
    realise (HeapLocal.unit b X x) ≠ Global.pure x :=
  Proofs.canonical_unit_ne b x h

end Silmaril.SSA.HeapLocal
