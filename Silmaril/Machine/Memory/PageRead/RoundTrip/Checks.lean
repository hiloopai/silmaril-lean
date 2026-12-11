module

import Silmaril.Machine.Memory.PageRead.RoundTrip.Thms

namespace Silmaril.Machine.Memory

open Silmaril.PageRead

-- One complete page cannot distinguish an extra byte from a missing tail.
example : Equivalent 2 ([1, 2] : List UInt8) ([1, 2, 3] : List UInt8) := by
  apply (equivalent_dense_iff (dense_list _) (dense_list _) (by decide)).mpr
  refine ⟨rfl, fun i hi => ?_⟩
  change i < 2 at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

-- A failed page can hide a defined byte, even at its first address.
private def partialMemory : Memory := ofReader (fun i => if i = 0 then some 9 else none)

example : Source.pages 2 partialMemory 1 = none := by decide
example : Source.pages 1 partialMemory 1 = some [9] := by decide

-- Repacking any list into one kernel leaf preserves all memory observations.
example (bs : List UInt8) :
    ofReader (ByteSource.byte? bs) = ofReader (KBytes.leaf bs.length (KBytes.leVal bs)).get? :=
  (eq_ofReader_iff _ (KBytes.leaf bs.length (KBytes.leVal bs))).mpr fun size =>
    (equivalent_ofReader bs size).trans (equivalent_leaf size bs).symm

end Silmaril.Machine.Memory
