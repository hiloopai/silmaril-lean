module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32WatReadback.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Render.Defs
public import Silmaril.Wasm.Binary.Core.Decode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32WatReadback

/-! # Wax's own `f32` constant WAT reads back as the module, every bit pattern

This is the f32 analogue of `ConstIntReadback`. It has **no premise**, and every theorem holds
for every `b : BitVec 32`: signed zeros, subnormals, normals, infinities and every NaN payload.
It reads back exactly the text that #9407 proves production `compileWat` emits,
`F32Wat.constF32WatText b`.

* `fn_f32Text`: the WebAssembly text relation `FN f32` holds between the decompiler's spelling
  `f32Text b` and `b`. This comes from the merged `NumZero`/`NumNonfinite`/`NumFinite` results,
  split by bit class.
* `sexpWatExec_constF32WatText`, `sexpWatFullExec_constF32WatText`: the production WAT
  lexer/bracketer reads the text as the identifier-form tree `constF32WaxTree b`. The body atom
  `f32Text b` is a `sym` atom: it is a plain word (#9407) and never starts with `$`.
* `parseSupported_constF32WaxTree`: production `parseSupported?` reads that tree as exactly
  `constF32 b`. The float step takes the head of `fnCands`, which is `b` because `FN` is
  functional.
* **`textCore_constF32WatText`**: production `CoreWat.textCore (constF32WatText b) = some
  (constF32 b)`, with exact bits.
* `roundTrip_constF32`: `decompile`, `render`, production `compileWat {} .plain`, then `textCore`
  returns `some (constF32 b)`.
* `bytes_wat_core_constF32`: from any bytes the production decoder reads as `constF32 b`. Every
  stage is named: `decompileBytes`, render, `compileWat` (the exact text), and `textCore` back to
  `constF32 b`.

**Not covered:** `f64`, and texts other than this emitted one.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32WatReadback

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

theorem fn_f32Text (b : BitVec 32) : Text.FN .f32 (F32ModuleLower.f32Text b).toList b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32WatReadback.fn_f32Text b

theorem sexpWatExec_constF32WatText (b : BitVec 32) :
    sexpWatExec? .core3 (F32Wat.constF32WatText b) = some (constF32WaxTree b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32WatReadback.sexpWatExec_constF32WatText b

theorem sexpWatFullExec_constF32WatText (b : BitVec 32) :
    sexpWatFullExec? .core3 (F32Wat.constF32WatText b) = some (constF32WaxTree b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32WatReadback.sexpWatFullExec_constF32WatText b

theorem parseSupported_constF32WaxTree (b : BitVec 32) :
    Binaryen.Toolkit.Wat.parseSupported? (constF32WaxTree b) = some (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32WatReadback.parseSupported_c b

/-- **Production `textCore` read-back** of Wax's emitted `f32` constant text, exact bits. -/
theorem textCore_constF32WatText (b : BitVec 32) :
    CoreWat.textCore (F32Wat.constF32WatText b) = some (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32WatReadback.textCore_constF32WatText b

/-- **Decompile → render → `compileWat` → `textCore`**, no premise. -/
theorem roundTrip_constF32 (b : BitVec 32) :
    ((Decompile.Convert.decompile (constF32 b)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore) =
      some (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32WatReadback.roundTrip_constF32 b

/-- **Bytes → Wax → WAT → Core**, from any bytes the production decoder accepts as `constF32 b`. -/
theorem bytes_wat_core_constF32 {b : BitVec 32} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constF32 b)) :
    ∃ s, Decompile.Convert.decompileBytes bytes =
        .ok (constModuleAst .f32 (Decompile.Convert.floatLit .f32 b)) ∧
      Render.render (constModuleAst .f32 (Decompile.Convert.floatLit .f32 b)) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (F32Wat.constF32WatText b) ∧
      CoreWat.textCore (F32Wat.constF32WatText b) = some (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32WatReadback.bytes_wat_core_constF32 hd

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32WatReadback
