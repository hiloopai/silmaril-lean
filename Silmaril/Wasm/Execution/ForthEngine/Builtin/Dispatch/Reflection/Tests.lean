module

import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Reflection.Thms
import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Structured.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms

/-! # A selected trap cannot turn into a value from a neighboring arm -/

namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch

open Core Numerics Register

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {f g : Frame}

private theorem fail : Forced P host ⟨s, f, expression [.unreachable]⟩ ⟨s, f, [.trap]⟩ :=
  .single ⟨.parametric .unreachable, fun _ h => h.unreachable_inv⟩

private theorem fail_exits : ResultExits P host 1 ⟨s, f, expression [.unreachable]⟩ := by
  apply Inversion.Structured.resultExits_of_atRest
  intro z run quiet
  rw [(fail.ends (fun _ => Core.Step.trap_stuck) quiet).mp run]
  exact ⟨.trap, rfl⟩

/-- Arm zero contains an escaping branch. Only arm one is reachable. -/
private def code : Expr :=
  emit [.intConst .i32 1] [[.intConst .i32 31, .br ⟨0⟩], [.unreachable]] [.intConst .i32 (-8)]

example : ResultExits P host 1 ⟨s, f, expression code⟩ :=
  exits (selector := [.intConst .i32 1]) (id := 1) (by decide) (fun _ => .refl) fail_exits

example (r : Result) :
    Steps P host ⟨s, f, expression code⟩ ⟨t, g, r.toAdmin⟩ ↔
      (⟨t, g, r.toAdmin⟩ : Config H) = ⟨s, f, [.trap]⟩ :=
  (steps_iff (selector := [.intConst .i32 1]) (id := 1) (by decide) (fun _ => .refl) fail_exits).trans
    (fail.ends (fun _ => Core.Step.trap_stuck) (fun _ => Core.Step.result_stuck r))

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch
