module

public import Silmaril.SSA.HeapLocal.Contrast.Defs

import Silmaril.Proofs.SSA.HeapLocal.Contrast

public section

namespace Silmaril.SSA.HeapLocal.Predicate

open _root_.SSA _root_.SSA.SepAlg
variable {A : Type} [DecidableEq A]

theorem probe_wp (l : A) : Heap.empty ∈ wp (probe l) (fun _ => {Heap.empty}) :=
  Proofs.probe_wp l

theorem allocate_wp [Infinite A] :
    Heap.empty ∈ wp (allocate A) (fun l => {Heap.single l (.num 0)}) :=
  Proofs.allocate_wp (A := A)

theorem release_wp (l : A) :
    Heap.single l (.num 0) ∈ wp (release l) (fun _ => {Heap.empty}) :=
  Proofs.release_wp l

/-- The frame is intact even when a test observes the new cell. -/
theorem probe_order (l : A) :
    (Heap.single l (.num 0), (true, l)) ∈ backward (probe l) (allocate A) Heap.empty ∧
    (Heap.single l (.num 0), (true, l)) ∉ forward (probe l) (allocate A) Heap.empty :=
  Proofs.probe_order l

/-- Releasing the location enables its immediate reuse. -/
theorem reuse (l : A) :
    let w := Heap.single l (.num 0)
    (w, ((), l)) ∈ forward (release l) (allocate A) w ∧
    (w, ((), l)) ∉ backward (release l) (allocate A) w :=
  Proofs.reuse l

/-- Global state can also sequence overlapping writes. -/
theorem overwrite (l : A) :
    forward (store l 0) (store l 1) (Heap.single l (.num 0)) ≠
    backward (store l 0) (store l 1) (Heap.single l (.num 0)) :=
  Proofs.overwrite l

end Silmaril.SSA.HeapLocal.Predicate
