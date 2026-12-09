module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource

open Silmaril.Wasm.Wax.Full

/-- Production read-back of Wasm bytes through the canonical two-parameter `i32` WAX source.
Only the AST comparison erases locations; `compileCore` consumes the parser's actual result. -/
def Readback (e : STree) (b : ByteArray) : Prop :=
  Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (treeMod .i32 (stCode e)) ∧
    Convert.decompileBytes b = .ok (boundModuleAst .i32 [e.wax]) ∧
    Render.render (boundModuleAst .i32 [e.wax]) = .ok (stModuleText e) ∧
    ∃ p, parseBytes (stModuleText e).toUTF8 = .ok p ∧
      relocModule Loc.dummy p = boundModuleAst .i32 [e.wax] ∧
      RoundTrip.compileCore p = .ok (treeMod .i32 (stCode e))

end Silmaril.Wasm.Wax.Full.Decompile.Param.STreeBytesSource
