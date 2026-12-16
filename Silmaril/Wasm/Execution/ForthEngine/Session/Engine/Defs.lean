module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Module.Instance
public import Silmaril.Wasm.Execution.ForthEngine.Step.Command
public import Silmaril.Wasm.Execution.ForthEngine.Run.Spec

/-! # Client commands of the resident Core engine -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Engine

open Core
open ForthEngine.Run (Executes status)

def exportOf : Step.Basic → Module.Export
  | .reset => .reset | .append _ => .append | .push _ => .push | .enter _ => .enter
  | .peek _ => .peek | .depth => .depth | .pc => .pc | .step => .step

inductive Cmd where
  | basic (op : Step.Basic)
  | run (fuel : Cell)
  | drive
  | initialize
  deriving DecidableEq, Repr

def Cmd.encode : Cmd → Request
  | .basic op => ⟨(exportOf op).name, op.args.map Val.i32⟩
  | .run fuel => ⟨Module.Export.run.name, [.i32 fuel]⟩
  | .drive => ⟨Module.Export.drive.name, []⟩
  | .initialize => ⟨"initialize", []⟩

variable {S H : Type}

/-- Extend a single-command semantics to the engine client interface.
Unlimited drive has a reply only after a finite sequence of steps ending in
halt, an error status, a trap or a throw. Zero fuel pauses immediately. -/
def command (basic : Transition S Step.Basic Result) (init : Option (S → S)) :
    Transition S Cmd Reply := fun s op t a =>
  match op with
  | .basic b => ∃ r, basic s b t r ∧ a = .done r
  | .run fuel => ∃ k r, Executes (fun x => basic x .step) (some fuel.toNat) k s t r ∧ a = .done r
  | .drive => ∃ k r, Executes (fun x => basic x .step) none k s t r ∧ a = .done r
  | .initialize =>
    match init with
    | none => t = s ∧ a = .rejected
    | some install => t = install s ∧ a = .done (status 0)

/-- The named Core call, before any decoding or projection of the answer. -/
def named (P : Numerics.Profile) (host : HostSemantics H) (mi : ModuleInst) :
    Transition (Store H) Cmd Reply := fun s op => Call P host mi s op.encode

/-- Operate on actual interpreter function addresses. Core function addresses
start at `base` even when the number of imported words is different. -/
def invoked (P : Numerics.Profile) (host : HostSemantics H) (base : Nat) :
    Transition (Store H) Step.Basic Result :=
  fun s b t r => Entry.Finishes P host (invoke s (base + (exportOf b).ordinal) (b.args.map Val.i32))
    ⟨t, {}, r.toAdmin⟩ r

/-- Bindings needed at every step boundary, including after a trap or throw. -/
structure Resident (mi : ModuleInst) (n base : Nat) (bodies : Module.Bodies) (s : Store H) : Prop where
  installed : Module.Installed s mi n base bodies
  valid : StoreOk s

/-- Both wrappers must call the resident step function by its module index. -/
structure Loops (n : Nat) (bodies : Module.Bodies) : Prop where
  run : Module.Export.run.func n bodies =
    ForthEngine.Run.runFunc (Module.Export.run.typeIdx n) (Module.Export.step.idx n)
  drive : Module.Export.drive.func n bodies =
    ForthEngine.Run.driveFunc (Module.Export.drive.typeIdx n) (Module.Export.step.idx n)

end Silmaril.Wasm.Execution.ForthEngine.Session.Engine
