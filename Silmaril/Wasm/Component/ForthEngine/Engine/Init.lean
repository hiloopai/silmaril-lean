module

public import Silmaril.Wasm.Component.ForthEngine.Session.Defs

/-! # Registering the imported words of a resident Forth component -/

@[expose] public section
namespace Silmaril.Wasm.ForthEngineComponent

def Input.register : Input true := ⟨.initialize, by decide, [], rfl⟩

def statusOut (v : BitVec 32) : Component.CallOutcome := .resolved (some [.int .s32 v.toInt])

end Silmaril.Wasm.ForthEngineComponent
