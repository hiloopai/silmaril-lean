module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Correctness

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics

/-- Evaluate the same attached syntax under an extended algebra. -/
theorem evalMatchedWith (algebra : PointerSupport.Semantics.Algebra Value) (a : MemoryAssertions.Capture)
    (fuel i : Nat) (t : Tree) (h : matchesTree a fuel i t = true) :
    evalWith algebra a fuel i = evalTreeWith algebra a fuel t := foldProof algebra a fuel i t h

/-- Evaluation of a matched actual reference agrees with the exact typed tree,
including the constructor referenced by a tester's declaration parameter. -/
theorem evalMatched (v : Valuation) (a : MemoryAssertions.Capture) (fuel i : Nat) (t : Tree)
    (h : matchesTree a fuel i t = true) : eval v a fuel i = evalTree v a fuel t :=
  evalMatchedWith (apply v) a fuel i t h

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {c : Capture}
  {l : Linked s m c} {loc : SameLocation.Capture} {p : PointerSupport.Capture}
  {w : WritePayload.Capture} {bnd : TargetBounds.Capture}

theorem Attributed.guards (rf : Attributed l) (v : Valuation) (sat : Holds v c) (i : Event) :
    v.act i.val = PointerSupport.Semantics.active v.pnvi i := checked_guards rf v sat i

theorem Attributed.types (rf : Attributed l) (v : Valuation) (sat : Holds v c) (i : Event) :
    v.ty i.val = typeAt i := checked_types rf v sat i

/-- From the actual RF, guard/type/rval, pointer, write, and signed setup
assertions in one valuation, every admitted read chooses an active Store at
zero offset. The unspecified initial source is not ruled out here. -/
theorem Attributed.reads (rf : Attributed l) (ptrs : PointerSupport.Semantics.Attributed s m loc p)
    (writes : WritePayload.Semantics.Attributed k.shape m p w) (target : TargetBounds.Linked s m bnd)
    (v : Valuation) (sat : Holds v c) (pointerSat : PointerSupport.Semantics.Holds v.pnvi p)
    (writeSat : WritePayload.Semantics.Holds v.write w) (setup : TargetBounds.Holds bnd v.guard) (r : Read) :
    ReadResult v r :=
  consequencesProof rf ptrs writes target v sat pointerSat writeSat setup r

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics
