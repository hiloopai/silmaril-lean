module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Proofs
open Core.Closure Core.Closure.Executor Core.Closure.Executor.ClassStatement

 theorem prefix_sound {table : CodeTable} {globals : GlobalLookup} {fuel source events final}
    (derivation : Prefix table globals fuel source events final) :
    runPrefixWith table globals .stock fuel source = (events, final) := by
  induction derivation with
  | zero => rfl
  | stopped blocked =>
    have h : advanceWith table globals .stock _ = none := by
      cases eqn : advanceWith table globals .stock _ with
      | none => rfl
      | some pair => exact False.elim (blocked pair.1 pair.2 (stepWith_iff.mpr eqn))
    simp [runPrefixWith, h]
  | step edge rest ih => simp [runPrefixWith, stepWith_iff.mp edge, ih]

 theorem prefix_complete (table : CodeTable) (globals : GlobalLookup) (fuel : Nat) (source : State) :
    Prefix table globals fuel source (runPrefixWith table globals .stock fuel source).1
      (runPrefixWith table globals .stock fuel source).2 := by
  induction fuel generalizing source with
  | zero => exact .zero source
  | succ fuel ih =>
    cases h : advanceWith table globals .stock source with
    | none =>
      simp only [runPrefixWith, h]
      exact .stopped (by intro label next edge; have := stepWith_iff.mp edge; simp [h] at this)
    | some pair =>
      simpa only [runPrefixWith, h] using Prefix.step (stepWith_iff.mpr h) (ih pair.2)

 theorem allocation_rejection {space : Namespace} {context : CallContext} {plan : Plan}
    (prefix : CheckedPrefix space context plan) {events : List Event} {error : RuntimeError} {heap : Heap}
    (derivation : RejectsAllocation space context plan prefix events error heap) :
    runPreparedClass space context plan = (events, .error (.rejected .allocate (.defined error)) heap) := by
  cases derivation with
  | reached run =>
    obtain ⟨object, captured⟩ := prefix.captured
    have prepareRun := prefix_sound prefix.prepareRun
    have allocateRun := prefix_sound run
    simp only [runPreparedClass, captured]
    simp only [runWith, prefix.header, liftResult, Reached.next]
    simp only [invokeOrdinary, prepareRun, settleState, Reached.next]
    simp only [liftCheck, withHeap, prefix.checked, liftResult, Reached.next]
    simp only [prefix.body, liftResult, Reached.next, prefix.allocate]
    simp only [invokeOrdinary, allocateRun, settleState, Reached.next]
    simp

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Proofs
