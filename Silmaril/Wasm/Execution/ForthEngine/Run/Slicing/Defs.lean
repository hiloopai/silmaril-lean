module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Defs

/-! # Runner addresses for resuming from a saved Core store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run
open Core Numerics Validation

variable {H : Type}

/-- The current store contains the bounded wrapper with the given step binding. -/
def RunAt (mi : ModuleInst) (idx : FuncIdx) (a : Nat) (s : Store H) : Prop :=
  ∃ fi ty, s.funcs[a]? = some fi ∧ fi.module = mi ∧ fi.code = .wasm (runFunc ty idx) ∧
    Expand fi.type (.func (.cons .i32 .nil) (.cons .i32 .nil))

/-- The current store contains the unlimited wrapper with the given step binding. -/
def DriveAt (mi : ModuleInst) (idx : FuncIdx) (a : Nat) (s : Store H) : Prop :=
  ∃ fi ty, s.funcs[a]? = some fi ∧ fi.module = mi ∧ fi.code = .wasm (driveFunc ty idx) ∧
    Expand fi.type (.func .nil (.cons .i32 .nil))

/-- Finite invocation on a single i32 argument. The nullary form is `Invoked`. -/
def InvokedWithFuel (P : Profile) (host : HostSemantics H) (a : Nat) (fuel : BitVec 32)
    (s t : Store H) (r : Result) : Prop :=
  Entry.Finishes P host (invoke s a [.i32 fuel]) ⟨t, {}, r.toAdmin⟩ r

end Silmaril.Wasm.Execution.ForthEngine.Run
