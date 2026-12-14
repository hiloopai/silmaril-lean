module

public import Silmaril.Wasm.Component.Binary.Encode.Defs
public import Silmaril.Wasm.Execution.ForthLinked.Bytes

/-! # A Forth component with one Core module import -/

@[expose] public section
namespace Silmaril.Wasm.ForthVMComponent.Linked
open Component.Binary

/-- The caller supplies a whole Core module at instantiation. No word
implementation is embedded in these bytes. -/
def ast : Ast := .mk [
  .coreTypes [.module [.type ⟨[.i32], [.i32]⟩, .export "word" (.func 0)]],
  .imports [⟨↑"dict", .coreModule 0⟩],
  .coreInstances [.instantiate 0 []],
  .coreModule Execution.ForthLinked.bytes,
  .coreInstances [.instantiate 1 [("dict", 0)]],
  .aliases [⟨.core .func, .coreExport 1 "eval"⟩],
  .types [.func { params := [("a", .prim .u32), ("ax", .prim .u32)], result := some (.prim .s64) }],
  .canons [.lift 0 [] 0],
  .exports [⟨↑"eval", ⟨.func, 0⟩, none⟩]]

def bytes : ByteArray := (encode ast).getD .empty

end Silmaril.Wasm.ForthVMComponent.Linked
