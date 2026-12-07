module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntReadback.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntWat.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamConstIntReadback

/-! # `CoreWat` read-back of the integer-constant module's native WAT, both widths

**The reader** (`sexpWatFullExec_constWatText`). The production byte-level reader
`sexpWatFullExec? .core3` reads Wax's native text `constWatText t b` as the identifier-form tree
`constWaxTree t b`, for every `t` and `b : BitVec t.width`.

**Read-back** (`textCore_constWatText`). `CoreWat.textCore` is that reader followed by the
supported parser `parseSupported?`. It reads `constWatText t b` back as exactly the Core module
`constModule (.num (.int t)) (.intConst t b)`, with the same bits.

**Round trips through production `compileWat`** (`roundTrip_constI64`, `roundTrip_constI32`). From
the module, production `Convert.decompile`, `Render.render`, `Pipeline.compileWat {} .plain` and
`CoreWat.textCore` return the module, for every bit pattern of both widths. There is no premise.

**Scope.** This is the fixed zero-parameter, single-function constant template only. It is
identifier-form text read by the source elaborator. There is no validation or byte claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- **The production reader** on the native text. -/
theorem sexpWatFullExec_constWatText (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    sexpWatFullExec? .core3 (constWatText t b) = some (constWaxTree t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntReadback.sexpWatFullExec_constWatText t b

/-- **Read-back**: `CoreWat.textCore` returns the module. -/
theorem textCore_constWatText (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    CoreWat.textCore (constWatText t b) = some (constModule (.num (.int t)) (.intConst t b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntReadback.textCore_constWatText t b

/-- **The `i64` round trip** through production `compileWat`. -/
theorem roundTrip_constI64 (b : BitVec 64) :
    ((Decompile.Convert.decompile (constI64 b)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (constI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntReadback.roundTrip_constI64 b

/-- **The `i32` round trip** through production `compileWat`. -/
theorem roundTrip_constI32 (b : BitVec 32) :
    ((Decompile.Convert.decompile (constI32 b)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ConstIntReadback.roundTrip_constI32 b

end Silmaril.Wasm.Wax.Full.Decompile.Param
