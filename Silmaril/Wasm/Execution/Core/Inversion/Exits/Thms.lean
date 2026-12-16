module

public import Silmaril.Wasm.Execution.Core.Inversion.Exits.Defs
import Silmaril.Proofs.Wasm.Execution.Core.Inversion.Exits.Result

/-! # Leaving Core labels and frames -/

public section
namespace Silmaril.Wasm.Execution.Core

open Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H}
  {s : Store H} {f F : Frame} {n : Nat} {cont : Expr} {b out : List Admin}

/-- Execute an exit under any profile and host. -/
theorem LabelExit.step (h : LabelExit n cont b out) :
    Step P host ⟨s, f, [.label n cont b]⟩ ⟨s, f, out⟩ :=
  Proofs.Wasm.Execution.Core.Inversion.Exits.label_step h

theorem FrameExit.step (h : FrameExit s F n b out) :
    Step P host ⟨s, f, [.frame n F b]⟩ ⟨s, f, out⟩ :=
  Proofs.Wasm.Execution.Core.Inversion.Exits.frame_step h

/-- With no loop continuation the output cannot step on its own. -/
theorem LabelExit.stuck_out (h : LabelExit n [] b out) (c : Config H) :
    ¬ Step P host ⟨s, f, out⟩ c :=
  Proofs.Wasm.Execution.Core.Inversion.Exits.label_stuck_out h c

theorem LabelExit.result (r : Result) : LabelExit n cont r.toAdmin r.toAdmin :=
  Proofs.Wasm.Execution.Core.Inversion.Exits.label_result r

theorem LabelExit.of_result {r : Result} (h : LabelExit n cont r.toAdmin out) :
    out = r.toAdmin :=
  Proofs.Wasm.Execution.Core.Inversion.Exits.label_of_result h

/-- Unlike an ordinary fall-through at a label, a frame checks result arity. -/
theorem FrameExit.result (r : Result) (arity : ∀ vs, r = .values vs → vs.length = n) :
    FrameExit s F n r.toAdmin r.toAdmin :=
  Proofs.Wasm.Execution.Core.Inversion.Exits.frame_result r arity

theorem FrameExit.of_result {r : Result} (h : FrameExit s F n r.toAdmin out) :
    out = r.toAdmin ∧ (∀ vs, r = .values vs → vs.length = n) :=
  Proofs.Wasm.Execution.Core.Inversion.Exits.frame_of_result h

end Silmaril.Wasm.Execution.Core
