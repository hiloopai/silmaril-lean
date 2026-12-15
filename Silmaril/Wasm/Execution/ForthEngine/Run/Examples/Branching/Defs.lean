module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reflection.Defs

/-! # Nondeterministic calls to a nullary host function -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Branching

open Core Validation

/-- A host answer leaves the store unchanged. Each poll can independently
return zero or trap. There is no divergent host outcome. -/
def host : HostSemantics Unit
  | _, s, [], .returned t r => t = s ∧ (r = status 0 ∨ r = .trap)
  | _, _, _, _ => False

def signature (params : Ty (.list .val)) : DefType :=
  .defn (.group (.cons (.sub true .nil (.func params (.cons .i32 .nil))) .nil)) 0

def inst : ModuleInst where
  types := [signature .nil, signature (.cons .i32 .nil)]
  funcs := [0, 1, 2]

def step : FuncInst Unit := ⟨signature .nil, {}, .host ()⟩
def run : FuncInst Unit := ⟨signature (.cons .i32 .nil), inst, .wasm (runFunc ⟨1⟩ ⟨0⟩)⟩
def drive : FuncInst Unit := ⟨signature .nil, inst, .wasm (driveFunc ⟨0⟩ ⟨0⟩)⟩

def store : Store Unit where
  funcs := [step, run, drive]

end Silmaril.Wasm.Execution.ForthEngine.Run.Examples.Branching
