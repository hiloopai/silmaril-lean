module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Invocation
public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Engine.Loops

/-! # Exact finite behavior of the two resident loop exports -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine

open Core Numerics Validation SingleThreaded.Det
open ForthEngine.Run (Executes status Stops StepOK)
variable {H : Type} {P : Profile} {host : HostSemantics H}
  {mi : ModuleInst} {n base : Nat} {bodies : Module.Bodies}
  {s t : Store H} {r : Reply} {b : Step.Basic}

theorem basic_admitted (hi : Module.Installed s mi n base bodies) (op : Step.Basic) :
    Admitted mi s (Cmd.basic op).encode (base + (exportOf op).ordinal) :=
  Proofs.basic_admitted hi op

theorem basic_iff (hi : Module.Installed s mi n base bodies) :
    named P host mi s (.basic b) t r ↔ ∃ a, invoked P host base s b t a ∧ r = .done a :=
  Proofs.basic_iff hi

/-- Applies even to a malformed request, a trap or a throw. Installation
and store validity alone do not imply private-memory noninterference. -/
theorem Resident.after {q : Request} (hh : host = noHost ∨ HostOk host)
    (h : Resident mi n base bodies s) (call : Call P host mi s q t r) :
    Resident mi n base bodies t :=
  Proofs.preserves hh h call

/-- Derived from Core preservation and the installed signature of step.
There is no progress or termination premise on step. -/
theorem step_ok (hh : host = noHost ∨ HostOk host) (hi : Module.Installed s mi n base bodies) :
    StepOK P host mi (Module.Export.step.idx n) (base + Module.Export.step.ordinal)
      (Resident mi n base bodies) :=
  Proofs.step_ok hh hi

theorem run_iff (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies) (fuel : Cell) :
    named P host mi s (.run fuel) t r ↔ ∃ k a,
      Executes (fun x => invoked P host base x .step) (some fuel.toNat) k s t a ∧ r = .done a :=
  Proofs.run_iff hh hs code fuel

theorem drive_iff (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies) :
    named P host mi s .drive t r ↔ ∃ k a,
      Executes (fun x => invoked P host base x .step) none k s t a ∧ r = .done a :=
  Proofs.drive_iff hh hs code

/-- Slicing a drive into a bounded run and, only on a pause, another drive
preserves and reflects every finite Core result and the entire final store. -/
theorem slice_iff (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies) (fuel : Cell) {a : Result} :
    named P host mi s .drive t (.done a) ↔
      (named P host mi s (.run fuel) t (.done a) ∧ Stops a) ∨
      ∃ u, named P host mi s (.run fuel) u (.done (status 0)) ∧
        named P host mi u .drive t (.done a) :=
  Proofs.slice_iff hh hs code fuel

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine
