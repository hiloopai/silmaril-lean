module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Defs

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Client
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Physical

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain

open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation (Names)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded (Replay)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External (publicObservation)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (address rootTag writerTag protector start written)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program renaming Resource → ProgramResource, Names → ProgramNames
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public renaming Resource → PublicCallResource
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public (InterpAt Token Dead Preserves)

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program (TablesAt denote)
open Iris Iris.BI

/-- Every reachable running slot of the source is reducible after entering at empty main. -/
theorem source_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program 10)) start :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.source_safe

/-- Every reachable running slot of the target is reducible after entering at empty main. -/
theorem target_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program 0)) start :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.target_safe

/-- Check the eighteen actual target selections through the public return. -/
theorem sample_target :
    Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 18 0) stop :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.sample_target

/-- Match every returning target schedule. The unequal bytes are observed before cleanup. -/
theorem match_return (GF : BundledGFunctors.{0, 0, 0}) [CallResource.Resource GF]
    [TagView.Resource GF] [HeapView.Resource GF] {schedule : List Nat} {last : Example18.Pool}
    {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    value = result ∧ last = stop ∧
      (∃ rest, schedule = List.replicate 14 0 ++ rest ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 14 0) (checkpoint 0) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) (checkpoint 0) rest last) ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 14 0) (checkpoint 10) ∧
      Replay (Entry.Scheduled.Step (program 10)) 0 (checkpoint 10) stop ∧
      Replay (Entry.Scheduled.Step (program 10)) 0 start stop ∧
      (checkpoint 0).state.heap address = some (.integer 0) ∧
      (checkpoint 10).state.heap address = some (.integer 10) ∧
      CallResource.ProtectedAt (checkpoint 0).state protector writerTag address ∧
      CallResource.ProtectedAt (checkpoint 10).state protector writerTag address ∧
      stop.state.heap = Sparse.empty.heap ∧ stop.state.blocks = Sparse.empty.blocks ∧
      protector ∉ stop.state.calls :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.match_return GF run returned

/-- Pure finite refinement of the installed writer, public read, and cleanup
entry. The first conjunct records the guarded finite-return extraction at the
writer call, while the second records the complete empty-main replay. -/
theorem finite_return_refinement (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
    {schedule : List Nat} {last : Example18.Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    (∃ writerEnd writerValue,
      Replay (Activation.Step (Guarded.EmptyMain.program 10)) 0 Guarded.EmptyMain.ready writerEnd ∧
      writerEnd.threads[0]? = some (.inr writerValue) ∧
      publicObservation Guarded.EmptyMain.publicArg writerValue ∧
      CallResource.ProtectedAt (Guarded.EmptyMain.stop 0).state protector writerTag address ∧
      CallResource.ProtectedAt writerEnd.state protector writerTag address) ∧
    ∃ sourceEnd sourceValue,
      Replay (Entry.Scheduled.Step (program 10)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr sourceValue) ∧
      publicObservation value sourceValue ∧
      Source.StateWF last.state ∧ Source.StateWF sourceEnd.state ∧
      Dead last.state sourceEnd.state protector ∧
      last.state.heap address = Sparse.empty.heap address ∧
      sourceEnd.state.heap address = Sparse.empty.heap address :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.finite_return_refinement GF run returned

/-- The checked eighteen-selection target schedule is a nonvacuous instance
of the pure finite-return refinement. -/
theorem finite_sample (GF : BundledGFunctors.{0, 0, 0})
    [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF] :
    ∃ sourceEnd sourceValue,
      Replay (Entry.Scheduled.Step (program 10)) 0 start sourceEnd ∧
      sourceEnd.threads[0]? = some (.inr sourceValue) ∧
      publicObservation result sourceValue ∧
      Source.StateWF stop.state ∧ Source.StateWF sourceEnd.state ∧
      Dead stop.state sourceEnd.state protector ∧
      stop.state.heap address = Sparse.empty.heap address ∧
      sourceEnd.state.heap address = Sparse.empty.heap address :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.finite_sample GF

variable {GF : BundledGFunctors.{0, 0, 0}} [CallResource.Resource GF]
  [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

/-- The isolated two-tag write preserves physical well-formedness. -/
theorem written_wf (value : Int) : Source.StateWF (Guarded.EmptyMain.written value) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.written_wf value

theorem closed_wf : Source.StateWF closed :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.closed_wf

theorem closed_dead : Dead closed closed protector :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.closed_dead

/-- Actual writer-tag copy of the stored byte with the physical protector live. -/
theorem written_copy (value : Int) :
    (Guarded.EmptyMain.written value).copy ⟨address, writerTag, 1⟩ =
      some ([.integer value], Guarded.EmptyMain.written value) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.written_copy value

/-- The activated one-byte snapshot executes its implicit write without
changing either explicit block entry. -/
theorem close_snapshot :
    plan.Covers (Guarded.EmptyMain.written 0).blocks protector ∧
    (∀ b tree, (Guarded.EmptyMain.written 0).blocks b = some tree → ∀ off,
      ProtectorEnd.ActivatedExit (tree.map (Sparse.Item.project off)) (Guarded.EmptyMain.written 0).calls
        protector (writerAt b off)) ∧
    ProtectorEnd.accessAll (Guarded.EmptyMain.written 0).blocks (Guarded.EmptyMain.written 0).calls
      protector plan = some (Guarded.EmptyMain.written 0).blocks :=
  ⟨Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.covering,
    Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.shape,
    Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.close_access_stable⟩

/-- The actual close of the activated fixture. -/
theorem close_leaf :
    SuffixStep (Guarded.EmptyMain.written 0) (exit protector) (.inl afterExit) closed :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.close_leaf

/-- Every physical close of this snapshot reaches the same state. -/
theorem close_canonical {next : Sparse.State} {out : Thread}
    (actual : SuffixStep (Guarded.EmptyMain.written 0) (exit protector) out next) : next = closed :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.close_canonical actual

/-- Consume initialized writer ownership through publication, close, and free on the actual heaps. -/
theorem restored_cleanup :
    ⊢ |==> ∃ names : Names,
      ⌜SuffixStep (written 0) (exit protector) (.inl afterExit) closed ∧
        protector ∉ closed.calls ∧ closed.heap = (written 0).heap ∧
        PrefixHead (.free (.place ⟨address, writerTag, 1⟩)) closed (.val [.poison]) freed []⌝ ∗
      PublicWorld (GF := GF) names Eq ∅ publishedTags freed freed ∗
      TagView.Fragment names.tags writerTag .publicTag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.restored_cleanup (GF := GF)

/-- Use the owned entry and writer functions to dispatch from empty main through
both protected stores, then carry those same program resources through cleanup. -/
theorem restored_cleanup_with_tables [ProgramResource GF] :
    ⊢ |==> ∃ installed : ProgramNames, ∃ names : Names,
      Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.TablesAt installed (entryTable 0) (entryTable 10) ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 14 0) (checkpoint 0) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 14 0) (checkpoint 10) ∧
        SuffixStep (written 0) (exit protector) (.inl afterExit) closed ∧
        PrefixHead (.free (.place ⟨address, writerTag, 1⟩)) closed (.val [.poison]) freed []⌝ ∗
      PublicWorld (GF := GF) names Eq ∅ publishedTags freed freed ∗
      TagView.Fragment names.tags writerTag .publicTag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.restored_cleanup_with_tables

/-- Register the installed writer after publication, then consume its empty
call fragment at the actual paired close. -/
theorem public_call_lifecycle [ProgramResource GF] [PublicCallResource GF] :
    ⊢ |==> ∃ installed : ProgramNames, ∃ names : Names, ∃ registry : GName,
      TablesAt installed (entryTable 0) (entryTable 10) ∗
      InterpAt (GF := GF) registry names.calls (Iris.Std.insert ∅ protector ()) closed closed ∗
      Token registry protector ∗ PublicWorld names Eq ∅ publishedTags closed closed ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (program 0)) start (List.replicate 15 0) afterClose ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (program 10)) start (List.replicate 17 0) afterClose ∧
        Dead closed closed protector⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.public_call_lifecycle

/-- Start the composite at empty main and use the same names at the actual
installed-program close endpoints, including the public token's dead evidence. -/
theorem composite_close [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      Composite.Interp (GF := GF) names (entryTable 0) (entryTable 10) Eq
        { Composite.Maps.empty with tags := publishedTags, publicCalls := Iris.Std.insert ∅ protector () }
        afterClose.state afterClose.state ∗
      Token names.publicCalls protector ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 0))) start
          (List.replicate 15 0) afterClose ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 17 0) afterClose ∧ Dead afterClose.state afterClose.state protector⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.composite_close

/-- Relate the public pointer actually returned by both installed writers,
then publish the aligned byte and recover its resource-valued observation. -/
theorem composite_publication_heap [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      Composite.WithPublicHeap (GF := GF) names (entryTable 0) (entryTable 10) Eq
        { Composite.Maps.empty with calls := callEntry protector ∅, tags := publishedTags }
        (written 0) (written 0) ∗
      CallResource.Fragment names.borrow.calls protector ∅ ∗
      PublicScalar.Related names.borrow.tags names.publicCalls (.pointer address rootTag) (.pointer address rootTag) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (written 0) (written 0) address ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 0))) start
          (List.replicate 13 0) (writerResult 0) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 13 0) (writerResult 10) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 16 0) (checkpoint 0) ∧
        rootTag < (written 0).nextTag ∧
        ∃ value : Sparse.Scalar, (written 0).heap address = some value ∧
          PublicScalar.Observation (.integer 0) value⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.composite_publication_heap

/-- Relate the public pointer actually returned by both installed writers,
then publish the aligned byte and recover its resource-valued observation. -/
theorem composite_publication [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      Composite.Interp (GF := GF) names (entryTable 0) (entryTable 10) Eq
        { Composite.Maps.empty with calls := callEntry protector ∅, tags := publishedTags }
        (written 0) (written 0) ∗
      CallResource.Fragment names.borrow.calls protector ∅ ∗
      PublicScalar.Related names.borrow.tags names.publicCalls (.pointer address rootTag) (.pointer address rootTag) ∗
      PublicScalar.At names.borrow.tags names.publicCalls (written 0) (written 0) address ∗
      ⌜Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 0))) start
          (List.replicate 13 0) (writerResult 0) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 13 0) (writerResult 10) ∧
        Concurrent.PoolSteps (Entry.Scheduled.Step (denote (entryTable 10))) start
          (List.replicate 16 0) (checkpoint 0) ∧
        rootTag < (written 0).nextTag ∧
        ∃ value : Sparse.Scalar, (written 0).heap address = some value ∧
          PublicScalar.Observation (.integer 0) value⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.composite_publication

/-- Using the installed publication's pointer result, execute the literal
follow-on allocation and pointer store. Both public bytes are interpreted,
including the old writer byte outside the allocation footprint. -/
theorem publication_pointer_extension_world [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      Composite.WithPublicHeap (GF := GF) names (entryTable 0) (entryTable 10) Eq
        { Composite.Maps.empty with
          calls := callEntry protector ∅
          tags := Iris.Std.insert publishedTags (written 0).nextTag .publicTag }
        pointerExtension pointerExtension ∗
      TagView.Fragment names.borrow.tags (written 0).nextTag .publicTag ∗
      CallResource.Fragment names.borrow.calls protector ∅ ∗
      PublicScalar.At names.borrow.tags names.publicCalls pointerExtension pointerExtension address ∗
      PublicScalar.At names.borrow.tags names.publicCalls pointerExtension pointerExtension (2, 0) ∗
      ⌜Source.Steps (Entry.Allocation.Head (denote (entryTable 0))) 3 pointerExtensionCode (written 0)
          (.val [.poison]) pointerExtension ∧
        Source.Steps (Entry.Allocation.Head (denote (entryTable 10))) 3 pointerExtensionCode (written 0)
          (.val [.poison]) pointerExtension ∧
        pointerExtension.heap address = some (.integer 0) ∧
        pointerExtension.heap (2, 0) = some (.pointer address rootTag)⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.publication_pointer_extension_world

/-- Using the installed publication's pointer result, execute the literal
follow-on allocation and pointer store. Both public bytes are interpreted,
including the old writer byte outside the allocation footprint. -/
theorem publication_pointer_extension [ProgramResource GF] [PublicCallResource GF] [Taint.Resource GF] :
    ⊢ |==> ∃ names : Composite.Names,
      PublicHeap.Related (GF := GF) names.borrow.tags names.publicCalls
        (CallResource.Simulation.heapletProjection pointerExtension.blocks.layout publishedTags ∅)
        (CallResource.Simulation.callProjection pointerExtension.blocks.layout (callEntry protector ∅))
        pointerExtension pointerExtension ∗
      PublicScalar.At names.borrow.tags names.publicCalls pointerExtension pointerExtension address ∗
      PublicScalar.At names.borrow.tags names.publicCalls pointerExtension pointerExtension (2, 0) ∗
      ⌜Source.Steps (Entry.Allocation.Head (denote (entryTable 0))) 3 pointerExtensionCode (written 0)
          (.val [.poison]) pointerExtension ∧
        Source.Steps (Entry.Allocation.Head (denote (entryTable 10))) 3 pointerExtensionCode (written 0)
          (.val [.poison]) pointerExtension ∧
        pointerExtension.heap address = some (.integer 0) ∧
        pointerExtension.heap (2, 0) = some (.pointer address rootTag)⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.publication_pointer_extension

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain
