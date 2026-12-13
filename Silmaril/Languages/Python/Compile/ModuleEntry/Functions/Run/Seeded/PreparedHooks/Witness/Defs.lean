module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Thms

/-! # Reifying successful checked preparation prefixes

This proof-only checker returns a certificate only after the separate service
checks and the independent prepare-hook derivation have been established. It is
not used by compilation, admission or execution.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks
open Core.Module.SeededCall (Namespace)
open Core.Closure Core.Closure.Executor Core.Closure.Executor.ClassStatement

/-- Recover actual intermediate witnesses, without assuming a runner result. -/
def checkedPrefix? (space : Namespace) (context : CallContext) (plan : Plan) :
    Option (CheckedPrefix space context plan) := by
  cases captured : context.frameBuiltins with
  | none => exact none
  | some object =>
    cases header : plan.header.prepareWith Preparation.ordinary context.table
        (callbackSession space context.heap).globals (classStatementBuilder space context) frame context.heap with
    | error failure heap => exact none
    | ok prepared prepareHeap =>
      cases run : runPrefixWith context.table (generatorGlobals space { context with heap := prepareHeap }) .stock
          hookFuel (.running prepareHeap frame (prepared.body Layout₀) []) with
      | mk events state =>
        cases state with
        | finished prepareFinal result =>
          cases result with
          | error error => exact none
          | ok prepareValue =>
            cases checked : prepared.checkedResult prepareFinal (.ok prepareValue) with
            | error failure => exact none
            | ok namespaceObject =>
              cases body : bodyAt Preparation.ordinary (callbackSession space context.heap).globals
                  prepareFinal namespaceObject plan.body with
              | error failure heap => exact none
              | ok bodyValue bodyHeap =>
                cases allocate : (ClassNew.Input.ofPrepared prepared namespaceObject).prepareWith
                    Preparation.ordinary context.table bodyHeap with
                | error failure heap => exact none
                | ok allocation allocationHeap =>
                  exact some {
                    captured := ⟨object, captured⟩, prepared, prepareHeap, prepareValue, prepareFinal,
                    prepareEvents := events, object := namespaceObject, bodyHeap, bodyValue, allocation, allocationHeap,
                    header, prepareRun := prefix_iff.mpr run, checked, body, allocate }
        | _ => exact none

/-- Data retained alongside an independent allocation rejection derivation. -/
structure AllocationRejection {space : Namespace} {context : CallContext} {plan : Plan}
    (checkedPrefix : CheckedPrefix space context plan) where
  events : List Event
  error : RuntimeError
  heap : Heap
  derivation : RejectsAllocation space context plan checkedPrefix events error heap

/-- Reify the allocation-hook prefix only when it ends in a defined error. -/
def allocationRejection? {space : Namespace} {context : CallContext} {plan : Plan}
    (checkedPrefix : CheckedPrefix space context plan) : Option (AllocationRejection checkedPrefix) := by
  cases run : runPrefixWith context.table
      (generatorGlobals space { context with heap := checkedPrefix.allocationHeap }) .stock hookFuel
      (.running checkedPrefix.allocationHeap frame (checkedPrefix.allocation.body Layout₀) []) with
  | mk events state =>
    cases state with
    | finished heap result =>
      cases result with
      | ok value => exact none
      | error error =>
        exact some ⟨checkedPrefix.prepareEvents ++ events, error, heap,
          .reached (prefix_iff.mpr run)⟩
    | _ => exact none

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks
