module

public import Silmaril.Languages.Starlark.Functions.CallDepth.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.CallDepth

public section

namespace Silmaril.Languages.Starlark.Functions.CallDepth

theorem enters_iff (stack : Stack) (frame : Frame) (out : EStateM.Result Fault Stack Unit) :
    Enters stack frame out ↔ enter frame stack = out :=
  Proofs.Languages.Starlark.Functions.CallDepth.enters_iff stack frame out

/-- The continuation sees precisely the last frame, then the original stack. -/
theorem leave_push (caller : Stack) (frame : Frame) :
    leave (caller.push frame) = some (frame, caller) := by simp [leave]

theorem beginCall_rejected {ε σ α : Type} {frame : Frame} {caller : Stack} {fault : Fault}
    (step : Enters caller frame (.error fault caller)) (bindArgs : Stack → EStateM ε σ α) (before : σ) :
    beginCall frame bindArgs (caller, before) = .error (.inl fault) (caller, before) := by
  simp [beginCall, (enters_iff ..).mp step]

theorem beginCall_bound {ε σ α : Type} {frame : Frame} {caller : Stack}
    {bindArgs : Stack → EStateM ε σ α} {before after : σ} {bound : α}
    (step : Enters caller frame (.ok () (caller.push frame)))
    (binding : bindArgs (caller.push frame) before = .ok bound after) :
    beginCall frame bindArgs (caller, before) = .ok bound (caller.push frame, after) := by
  simp [beginCall, (enters_iff ..).mp step, binding]

theorem beginCall_bindingFault {ε σ α : Type} {frame : Frame} {caller : Stack}
    {bindArgs : Stack → EStateM ε σ α} {before after : σ} {fault : ε}
    (step : Enters caller frame (.ok () (caller.push frame)))
    (binding : bindArgs (caller.push frame) before = .error fault after) :
    beginCall frame bindArgs (caller, before) = .error (.inr fault) (caller, after) := by
  simp [beginCall, (enters_iff ..).mp step, binding]

end Silmaril.Languages.Starlark.Functions.CallDepth
