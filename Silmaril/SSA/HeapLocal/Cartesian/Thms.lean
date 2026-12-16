module

public import Silmaril.SSA.HeapLocal.Allocation.Thms

import Silmaril.Proofs.SSA.HeapLocal.Cartesian

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable (A : Type) [DecidableEq A]

/-- Owning a cell and owning nothing cannot occur in the same fibre. -/
theorem product_empty : IsEmpty (product (pts A) (HeapSlice.unit A (Heap A))).carrier :=
  Proofs.product_empty A

variable [Infinite A]

/-- Freeing a cell inhabits the domain of a putative Cartesian strength.
There is no total computation in its codomain. -/
theorem no_cartesian_strength :
    IsEmpty (Hom (product (pts A) (T false (HeapSlice.unit A (Heap A))))
      (T false (product (pts A) (HeapSlice.unit A (Heap A))))) :=
  Proofs.no_cartesian_strength A

/-- Even partiality cannot make a Cartesian strength preserve the second projection. -/
theorem no_cartesian_projection (b : Bool)
    (f : Hom (product (pts A) (T b (HeapSlice.unit A (Heap A))))
      (T b (product (pts A) (HeapSlice.unit A (Heap A))))) :
    f.comp (map b (HeapSlice.snd _ _)) ≠ HeapSlice.snd _ _ :=
  Proofs.no_cartesian_projection A b f

end Silmaril.SSA.HeapLocal
