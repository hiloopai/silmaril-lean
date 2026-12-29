module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms

/-! # Bounded captured prepared-hook judgments

The checked prefix ends immediately before the allocation hook. Header and
prepared-body checks use the module lookup; hook steps use the captured lookup
at their actual entry heap. No premise identifies a whole runner with its output.
The boundary does not certify text parsing or arbitrary source compilation.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks
open Core.Module.SeededCall (Namespace)

open Core.Closure
open Core.Closure.Executor
open Core.Closure.Executor.ClassStatement

/-- Fuel bounds transitions, not visible events. A stopped state must have no
SOS successor; a live state can be retained only at the zero-fuel boundary. -/
inductive Prefix (table : CodeTable) (globals : GlobalLookup) :
    Nat → Core.Closure.Executor.State → List Event → Core.Closure.Executor.State → Prop where
  | zero (state) : Prefix table globals 0 state [] state
  | stopped {fuel state} : (∀ label next, ¬ StepWith table globals .stock state label next) →
      Prefix table globals (fuel + 1) state [] state
  | step {fuel state label next events final} : StepWith table globals .stock state label next →
      Prefix table globals fuel next events final →
      Prefix table globals (fuel + 1) state (label.toList ++ events) final

/-- A successful checked prefix. These are separate service boundaries, not a
runner-equality hypothesis. The object and heaps are the actual reached values.
Only allocation-hook rejection is observed by the first bounded increment. -/
structure CheckedPrefix (space : Namespace) (context : CallContext) (plan : Plan) where
  captured : ∃ object, context.frameBuiltins = some object
  prepared : ClassPrepare.Invocation
  prepareHeap : Heap
  prepareValue : Core.Closure.Value
  prepareFinal : Heap
  prepareEvents : List Event
  object : Core.Module.Dictionary.Object
  bodyHeap : Heap
  bodyValue : Core.Closure.Value
  allocation : ClassNew.Invocation
  allocationHeap : Heap
  header : plan.header.prepareWith Preparation.ordinary context.table
    (callbackSession space context.heap).globals (classStatementBuilder space context) frame context.heap =
      .ok prepared prepareHeap
  prepareRun : Prefix context.table (generatorGlobals space { context with heap := prepareHeap }) hookFuel
    (.running prepareHeap frame (prepared.body Layout₀) []) prepareEvents (.finished prepareFinal (.ok prepareValue))
  checked : prepared.checkedResult prepareFinal (.ok prepareValue) = .ok object
  body : bodyAt Preparation.ordinary (callbackSession space context.heap).globals prepareFinal object plan.body =
    .ok bodyValue bodyHeap
  allocate : (ClassNew.Input.ofPrepared prepared object).prepareWith Preparation.ordinary context.table bodyHeap =
    .ok allocation allocationHeap

/-- The allocation hook's independent SOS observation, retaining its final heap
and ordered events. Defined rejection is distinct from fault and exhaustion. -/
inductive RejectsAllocation (space : Namespace) (context : CallContext) (plan : Plan)
    (checkedPrefix : CheckedPrefix space context plan) : List Event → RuntimeError → Heap → Prop where
  | reached {events error heap} :
      Prefix context.table (generatorGlobals space { context with heap := checkedPrefix.allocationHeap }) hookFuel
        (.running checkedPrefix.allocationHeap frame (checkedPrefix.allocation.body Layout₀) []) events
        (.finished heap (.error error)) →
      RejectsAllocation space context plan checkedPrefix (checkedPrefix.prepareEvents ++ events) error heap

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks
