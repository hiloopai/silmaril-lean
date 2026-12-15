module

public import Silmaril.Wasm.Component.ForthEngine.Emit
public import Silmaril.Wasm.Component.Reference.Bridge.Defs

/-! # Scalar interface of a resident Forth component -/

@[expose] public section
namespace Silmaril.Wasm.ForthEngineComponent

open Component Component.Reference

/-- No arrays, references or pointers cross the canonical ABI. -/
def Method.export_ (m : Method) : SimpleExport :=
  let result : ValTy := match m.result with
    | .s64 => .s64
    | .u32 => .u32
    | _ => .s32
  ⟨m.name, ⟨List.replicate m.arity .u32, [result]⟩, m.ordinal⟩

/-- A well-shaped request on the selected interface. Every bit pattern
is allowed, including out-of-range PCs and unknown instruction tags. -/
structure Input (registered : Bool) where
  method : Method
  enabled : method ∈ Method.all registered
  args : List (BitVec 32)
  count : args.length = method.arity

end Silmaril.Wasm.ForthEngineComponent
