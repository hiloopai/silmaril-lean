module

public import Silmaril.SSA.AssertionIdeas.Examples.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Examples.Thms

/-! # Forward a read through a local call and eliminate a loop-carried cell -/

public section
namespace Silmaril.SSA.AssertionIdeas.Examples

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Examples
open Silmaril.SSA.AssertionPowerset _root_.SSA.SepAlg

variable {L V Y : Type} [DecidableEq L] {f : Beh (Heap L V) Y}
  {P : Set (Heap L V)} {Q : Post (Heap L V) Y}

/-- Neel Krishnaswami's §5.10. No strict locality, independence or
termination of the abstract instruction is required. -/
theorem worked (l : L) (zero : V) (isz : V → Bool) (hz : isz zero = true)
    (loc : Local f) (ok : P ⊆ raw f Q) (F : Set (Heap L V)) :
    Equation (pre l P F) (tested l zero f isz) (forwarded l zero f) (exits l zero Q F) :=
  Proofs.SSA.AssertionIdeas.Examples.worked l zero isz hz loc ok F

/-- The block bound to the second exit is immaterial. -/
theorem thread_jump {Z : Type} (l : L) (zero : V) (isz : V → Bool) (hz : isz zero = true)
    (loc : Local f) (ok : P ⊆ raw f Q) (F : Set (Heap L V))
    (left right other : Y → Beh (Heap L V) Z) {R : Post (Heap L V) Z}
    (ht : ∀ y, exits l zero Q F (.inl y) ⊆ raw (left y) R) :
    Equation (pre l P F) (seq (tested l zero f isz) (Sum.elim left right))
      (seq (forwarded l zero f) (Sum.elim left other)) R :=
  Proofs.SSA.AssertionIdeas.Examples.thread_jump l zero isz hz loc ok F left right other ht

/-- For every iteration count and outside heap, exactly one result
remains and the heap is unchanged. -/
theorem count_promoted (n w : Nat) : Promotion.allocated count n w = ret (w + n) :=
  Proofs.SSA.AssertionIdeas.Examples.count_promoted n w

end Silmaril.SSA.AssertionIdeas.Examples
