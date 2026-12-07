module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition

/-- Exact portable evaluation of the recorded installed root. Every original
factor must read as a Boolean; otherwise the installed read fails. -/
theorem eval_installed {a : MemoryAssertions.Capture} {it : Iteration} (l : Layout a it) (t : Admission.Table) :
    Admission.strict t a it.blocker.term =
      (l.factors.mapM (factor a t)).map (fun bs => .bool (!(bs.all id))) :=
  Proofs.eval_installed l t

/-- Any hypothetical next table that satisfies this particular installed
assertion has a false old factor. This does not supply a next solver model
or certify that the remaining solver queue is satisfied. -/
theorem loses_factor {a : MemoryAssertions.Capture} {it : Iteration} (l : Layout a it) (t : Admission.Table)
    (h : Admission.strict t a it.blocker.term = some (.bool true)) :
    ∃ i ∈ l.factors, factor a t i = some false :=
  Proofs.loses_factor l t h

/-- Conditional one-blocker transition: the same installed root changing
from false to true identifies an original factor changing from true to false. -/
theorem changes_factor {a : MemoryAssertions.Capture} {it : Iteration} (l : Layout a it)
    (old next : Admission.Table) (ho : Admission.strict old a it.blocker.term = some (.bool false))
    (hn : Admission.strict next a it.blocker.term = some (.bool true)) :
    ∃ i ∈ l.factors, factor a old i = some true ∧ factor a next i = some false :=
  Proofs.changes_factor l old next ho hn

/-- If a portable history actually has adjacent recorded iterations, its
successor snapshot includes the particular preceding block in the next slot. -/
theorem next_queue (c : Capture) (pre : List Iteration) (old next : Iteration) (post : List Iteration)
    (hc : check c = true) (h : c.iterations = pre ++ old :: next :: post) :
    next.beforeBlock = old.beforeBlock ++ [old.blocker.identity] :=
  Proofs.next_queue c pre old next post hc h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition
