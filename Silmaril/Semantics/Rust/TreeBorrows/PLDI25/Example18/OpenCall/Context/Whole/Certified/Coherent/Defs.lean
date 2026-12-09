module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent

open OpenCall (Program)

/-- Coherent local contracts for the two installed callees. At f the
invariant preserves the Reserved activation site. At g it preserves the
Active ownership and its private snapshot. A returning body must give
that ownership back; a divergent body keeps it along every match. -/
structure LocalCalls (m : PhaseScheduler.Model) : Prop where
  f : ∃ fn, m.sourceProgram "f" = some fn
  g : ∃ fn, m.sourceProgram "g" = some fn
  reserved : Context.Coherent.Lookup m.targetProgram m.sourceProgram "f" m.resultRel m.resultRel
    (fun _ _ => Reserved m)
  active : ∀ entryT entryS,
    Context.Coherent.Lookup m.targetProgram m.sourceProgram "g" m.resultRel m.resultRel
      (fun _ _ => CallOwnership m m.allowed entryT entryS)

/-- The contract is supplied at the model chosen by the real allocator. -/
@[expose] def CallsAtEntry (target source : Program) : Prop :=
  ∀ block, Entry.Allocation.FreshBlock EmptyMain.prepared.heap block →
    LocalCalls (Entry.Scheduled.model target source EmptyMain.noWrites Eq Eq EmptyMain.view
      EmptyMain.owners EmptyMain.prepared EmptyMain.referent.location EmptyMain.referent.tag
      block EmptyMain.fArg EmptyMain.fArg EmptyMain.gArg EmptyMain.gArg)

/-- The old finite observations and fair divergence transfer on the same
empty-main singleton pools. -/
structure Adequacy (target source : Program) : Prop extends Certified.Adequacy target source where
  fair : Concurrent.FairDiverges (Entry.Scheduled.Step target) EmptyMain.start →
    Concurrent.FairDiverges (Entry.Scheduled.Step source) EmptyMain.start

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent
