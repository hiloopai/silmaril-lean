module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Spec
public import Silmaril.Wasm.Execution.Core.Properties

/-! # The step call and the runner in the current Core store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run

open Core Numerics

variable {H : Type} (P : Profile) (host : HostSemantics H) (mi : ModuleInst) (idx : FuncIdx)

/-- Execute an actual direct call in any runner frame of this module.
The callee may change the store, but it leaves the caller's frame intact. -/
def StepCall (s t : Store H) (r : Result) : Prop :=
  ∀ f : Frame, f.module = mi → Steps P host ⟨s, f, [.plain (.call idx)]⟩ ⟨t, f, r.toAdmin⟩

/-- Possible divergence inside a single call, independent of caller locals. -/
def StepDiverges (s : Store H) : Prop :=
  ∀ f : Frame, f.module = mi → Diverges P host ⟨s, f, [.plain (.call idx)]⟩

/-- The actual initial frames, with a zero-initialized scratch local. -/
def runStart (s : Store H) (fuel : BitVec 32) : Config H :=
  ⟨s, .forCall mi [.i32 fuel] [i32], expression (runBody idx)⟩

def driveStart (s : Store H) : Config H :=
  ⟨s, .forCall mi [] [i32], expression (driveBody idx)⟩

end Silmaril.Wasm.Execution.ForthEngine.Run
