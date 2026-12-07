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

/-- A matched and satisfied Common `rval(Event) = loaded_int(SSA)` clause
forces the Event accessor to carry that SSA value. No RF selection or
whole-receipt admission is needed for this pointwise equality. -/
theorem readValue_of_clause (c : Capture) (v : Valuation) (r : Read)
    (shape : checkTerm c "rval" (readEvent r) (valueClause r) = true)
    (sat : evalTerm v c "rval" (readEvent r) = some (.bool true)) :
    v.rval (readEvent r).val = WritePayload.Semantics.LoadedTy.int (primitive v r) :=
  read_value_clause_proof c v r shape sat

/-- Satisfaction of a matched Common guard assertion transports the
scoped source guard to this Event, independently of the other rows. -/
theorem guard_of_clause (c : Capture) (v : Valuation) (i : Event)
    (shape : checkTerm c "guard" i (guardClause i) = true)
    (sat : evalTerm v c "guard" i = some (.bool true)) :
    v.act i.val = PointerSupport.Semantics.active v.pnvi i := guard_clause_proof c v i shape sat

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {c : Capture}
  {l : Linked s m c} {loc : SameLocation.Capture} {p : PointerSupport.Capture}
  {w : WritePayload.Capture} {bnd : TargetBounds.Capture}

theorem Attributed.guards (rf : Attributed l) (v : Valuation) (sat : Holds v c) (i : Event) :
    v.act i.val = PointerSupport.Semantics.active v.pnvi i := checked_guards rf v sat i

theorem Attributed.types (rf : Attributed l) (v : Valuation) (sat : Holds v c) (i : Event) :
    v.ty i.val = typeAt i := checked_types rf v sat i

/-- Both exact Common RF roots agree with the finite read check under scalar
operand specialization, for any selected Event (including nonstores and Create).
This is a read-root theorem, not a CAT or installed-queue satisfaction theorem. -/
theorem Attributed.scalarReadCheck_iff (rf : Attributed l) (v : Valuation) (r : Read) (source : Event)
    (witness : BaseWitness.Witness Branch.Rows) (active : Event → Bool)
    (h : ScalarReadSpecializes v r source witness active) :
    evalTerm v c "rf" (readEvent r) = some (.bool true) ↔
      witness.checkRead active (readEvent r) = true :=
  scalarReadCheckProof rf v r source witness active h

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
