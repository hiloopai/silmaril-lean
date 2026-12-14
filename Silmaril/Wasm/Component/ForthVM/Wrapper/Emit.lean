module

public import Silmaril.Wasm.Component.Binary.Encode.Defs

/-! # Binary shell for a scalar Forth interpreter export -/

@[expose] public section
namespace Silmaril.Wasm.ForthVMComponent.Wrapper
open Component.Binary

/-- Instantiate with no imports and lift the export with default options.
Parameter names match the reference scalar emitter. -/
def shell : List Section := [
  .coreInstances [.instantiate 0 []],
  .types [.func { params := [("a", .prim .u32), ("ax", .prim .u32)], result := some (.prim .s64) }],
  .aliases [⟨.core .func, .coreExport 0 "eval"⟩],
  .canons [.lift 0 [] 0],
  .exports [⟨↑"eval", ⟨.func, 0⟩, none⟩]]

/-- Embed the exact Core bytes once. -/
def ast (core : ByteArray) : Ast := .mk (.coreModule core :: shell)

/-- The encoder checks section lengths. Core validation is separate. -/
def encode? (core : ByteArray) : Option ByteArray := encode (ast core)

end Silmaril.Wasm.ForthVMComponent.Wrapper
