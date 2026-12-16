module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Session.Invocation
public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Defs
import Silmaril.Wasm.Execution.ForthEngine.Module.Thms
import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Thms
import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
import Silmaril.Wasm.Execution.ForthFunctions.Thms

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs

open Core Numerics Validation SingleThreaded.Det
open ForthEngine.Run (Executes status Stops StepOK)
variable {H : Type} {P : Profile} {host : HostSemantics H}
  {mi : ModuleInst} {n base : Nat} {bodies : Module.Bodies}
  {s t : Store H} {r : Reply} {b : Step.Basic}

theorem basic_admitted (hi : Module.Installed s mi n base bodies) (op : Step.Basic) :
    Admitted mi s (Cmd.basic op).encode (base + (exportOf op).ordinal) := by
  refine ⟨hi.lookup _, hi.invokeOk _ ?_⟩
  cases op <;> first
    | exact .nil
    | exact .cons (.num _) .nil
    | exact .cons (.num _) (.cons (.num _) .nil)

theorem basic_iff (hi : Module.Installed s mi n base bodies) :
    named P host mi s (.basic b) t r ↔ ∃ a, invoked P host base s b t a ∧ r = .done a :=
  Call.canonical_iff (basic_admitted hi b)

theorem preserves {q : Request} (hh : host = noHost ∨ HostOk host)
    (h : Resident mi n base bodies s) (call : Call P host mi s q t r) :
    Resident mi n base bodies t := by
  have post : StoreOk t ∧ Extend s t := by
    rcases hh with rfl | hh
    · exact call.preserves_noHost h.valid
    · exact call.preserves hh h.valid
  exact ⟨h.installed.of_extend post.2, post.1⟩

theorem step_ok (hh : host = noHost ∨ HostOk host) (hi : Module.Installed s mi n base bodies) :
    StepOK P host mi (Module.Export.step.idx n) (base + Module.Export.step.ordinal)
      (Resident mi n base bodies) := by
  refine ⟨hi.index _, fun s h => ⟨_, h.installed.atFunc .step, Module.Export.step.expand⟩, ?_⟩
  intro s t r h run
  have ok : ForthFunctions.Admits mi "step" ⟨[], ⟨s, none⟩⟩
      ⟨⟨base + Module.Export.step.ordinal, [], [.i32]⟩, [], []⟩ :=
    ⟨⟨h.installed.lookup .step, _, _, _, h.installed.atFunc .step, Module.Export.step.expand, rfl, rfl⟩,
      rfl, .nil⟩
  have result : StoreOk t ∧ Extend s t ∧ ResultTyped t r [.i32] := by
    rcases hh with rfl | hh
    · exact ForthFunctions.invocation_typed_noHost h.valid ok run
    · exact ForthFunctions.invocation_typed hh h.valid ok run
  obtain ⟨ht, ext, typed⟩ := result
  cases r with
  | trap => exact .inl .trap
  | throw a => exact .inl (.throw a)
  | values vs =>
    cases typed with
    | cons hv rest =>
      cases rest
      obtain ⟨x, rfl⟩ := hv.int_inv
      by_cases hx : x = 0
      · subst x
        exact .inr ⟨rfl, h.installed.of_extend ext, ht⟩
      · exact .inl (.code hx)

theorem run_iff (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies) (fuel : Cell) :
    named P host mi s (.run fuel) t r ↔ ∃ k a,
      Executes (fun x => invoked P host base x .step) (some fuel.toNat) k s t a ∧ r = .done a := by
  have ok : Admitted mi s (Cmd.run fuel).encode (base + Module.Export.run.ordinal) :=
    ⟨hs.installed.lookup .run, hs.installed.invokeOk .run (.cons (.num _) .nil)⟩
  rw [named, Call.canonical_iff ok]
  have eq (a : Result) := ForthEngine.Run.run_invoke_iff (fuel := fuel) (t := t) (r := a)
    (step_ok (P := P) hh hs.installed) hs (hs.installed.atFunc .run)
    (congrArg FuncCode.wasm code.run) Module.Export.run.expand
  constructor
  · rintro ⟨a, run, rfl⟩
    obtain ⟨k, h⟩ := (eq a).mp run
    exact ⟨k, a, h, rfl⟩
  · rintro ⟨k, a, h, rfl⟩
    exact ⟨a, (eq a).mpr ⟨k, h⟩, rfl⟩

theorem drive_iff (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies) :
    named P host mi s .drive t r ↔ ∃ k a,
      Executes (fun x => invoked P host base x .step) none k s t a ∧ r = .done a := by
  have ok : Admitted mi s Cmd.drive.encode (base + Module.Export.drive.ordinal) :=
    ⟨hs.installed.lookup .drive, hs.installed.invokeOk .drive .nil⟩
  rw [named, Call.canonical_iff ok]
  have eq (a : Result) := ForthEngine.Run.drive_invoke_iff (t := t) (r := a)
    (step_ok (P := P) hh hs.installed) hs (hs.installed.atFunc .drive)
    (congrArg FuncCode.wasm code.drive) Module.Export.drive.expand
  constructor
  · rintro ⟨a, run, rfl⟩
    obtain ⟨k, h⟩ := (eq a).mp run
    exact ⟨k, a, h, rfl⟩
  · rintro ⟨k, a, h, rfl⟩
    exact ⟨a, (eq a).mpr ⟨k, h⟩, rfl⟩

private theorem run_done (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies) (fuel : Cell) {a : Result} :
    named P host mi s (.run fuel) t (.done a) ↔
      ∃ k, Executes (fun x => invoked P host base x .step) (some fuel.toNat) k s t a := by
  rw [run_iff hh hs code]
  simp

private theorem drive_done (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies) {a : Result} :
    named P host mi s .drive t (.done a) ↔
      ∃ k, Executes (fun x => invoked P host base x .step) none k s t a := by
  rw [drive_iff hh hs code]
  simp

theorem slice_iff (hh : host = noHost ∨ HostOk host)
    (hs : Resident mi n base bodies s) (code : Loops n bodies) (fuel : Cell) {a : Result} :
    named P host mi s .drive t (.done a) ↔
      (named P host mi s (.run fuel) t (.done a) ∧ Stops a) ∨
      ∃ u, named P host mi s (.run fuel) u (.done (status 0)) ∧
        named P host mi u .drive t (.done a) := by
  rw [drive_done hh hs code]
  constructor
  · rintro ⟨k, h⟩
    rcases (Executes.split_iff fuel.toNat none).mp h with ⟨done, stop⟩ | ⟨u, _, pause, go, _⟩
    · exact .inl ⟨(run_done hh hs code fuel).mpr ⟨_, done⟩, stop⟩
    · have head := (run_done hh hs code fuel).mpr ⟨_, pause⟩
      exact .inr ⟨u, head, (drive_done hh (preserves hh hs head) code).mpr ⟨_, go⟩⟩
  · rintro (⟨done, stop⟩ | ⟨_, head, tail⟩)
    · obtain ⟨k, h⟩ := (run_done hh hs code fuel).mp done
      exact ⟨k, Executes.unbounded_iff.mpr ⟨_, h, stop⟩⟩
    · obtain ⟨k, h⟩ := (run_done hh hs code fuel).mp head
      obtain ⟨j, h'⟩ := (drive_done hh (preserves hh hs head) code).mp tail
      exact ⟨k + j, h.resume h'⟩

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine.Proofs
