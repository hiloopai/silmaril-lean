module

public import Silmaril.SSA.AssertionIdeas.Calls.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Calls.Thms

/-! # Exactness on extensions, and the boundary of the promotion theorem -/

public section
namespace Silmaril.SSA.AssertionIdeas.Promotion

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Promotion
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB _root_.SSA.SepAlg

/-- To use a strictly local instruction on a larger visible heap
it suffices to check strict locality on its specified footprint. -/
theorem exact_extension {H X : Type} [_root_.SSA.SepAlg H] {P : Set H} {f : Beh H X}
    (ex : Exact P f) {a b h : H} (m : a ∈ P) (j : Join a b h) : Exact {h} f :=
  Proofs.SSA.AssertionIdeas.Promotion.exact_extension ex m j

variable {L V : Type} [DecidableEq L]

/-- No address is lost, although the composite visible operation
allocate/free/return is not strictly local. -/
theorem with_temporary [Infinite L] (v : V) :
    allocated temporaryBlock () v = Heap.temporary (L := L) v :=
  Proofs.SSA.AssertionIdeas.Promotion.with_temporary v

/-- Ordinary locality does not suffice to delete the private cell.
On the empty heap the source has no results and the target returns. -/
theorem local_insufficient (v : V) :
    Local (Ghost.guard {Heap.empty (L := L) (V := V)} (ret ())) ∧
    allocated (L := L) emptyTest () v Heap.empty = ⊥ ∧
    parameterized (L := L) emptyTest ((), v) Heap.empty = ret () Heap.empty :=
  Proofs.SSA.AssertionIdeas.Promotion.local_insufficient v

end Silmaril.SSA.AssertionIdeas.Promotion
