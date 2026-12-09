module

import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # The numeric-constant modules against the production renderer and lexer (executable evidence)

`#guard` runs in the interpreter, not the kernel. On sample bit patterns, these check that
production `Render.render` of the decompiled module lexes to its `constModKinds`:

* `i64`: 0, small values, both extremes and negatives;
* `f32` and `f64`: signed samples, namely ±0, ±1, ±inf, positive and negative NaN payloads,
  subnormals and extremes.

The theorems for every bit pattern are in `LexInt.NumModule.Thms`. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.NumModule.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param

def check (b : BitVec 64) : Bool :=
  match Render.render (constModuleAst .i64 (Decompile.Convert.intLit .i64 b)) with
  | .ok s => match lex s.toUTF8 with
    | .ok ts => ts.toList.map (·.tok) == constModKinds "i64" (leafKinds .i64 0 b)
    | .error _ => false
  | .error _ => false

#guard [0, 1, 42, 9223372036854775807, BitVec.intMin 64, -1, -42].all check

def checkF32 (b : BitVec 32) : Bool :=
  match Render.render (constModuleAst .f32 (Decompile.Convert.floatLit .f32 b)) with
  | .ok s => match lex s.toUTF8 with
    | .ok ts => ts.toList.map (·.tok) ==
        constModKinds "f32" (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat))
    | .error _ => false
  | .error _ => false

def checkF64 (b : BitVec 64) : Bool :=
  match Render.render (constModuleAst .f64 (Decompile.Convert.floatLit .f64 b)) with
  | .ok s => match lex s.toUTF8 with
    | .ok ts => ts.toList.map (·.tok) ==
        constModKinds "f64" (floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat))
    | .error _ => false
  | .error _ => false

-- signed samples: ±0, ±1, ±inf, positive and negative NaN payloads, subnormals, extremes
#guard [0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000,
  0xffc00001, 0x00000001, 0x807fffff, 0x7f7fffff].all (fun n => checkF32 (BitVec.ofNat 32 n))
#guard [0x0, 0x8000000000000000, 0x3ff0000000000000, 0x7ff0000000000000, 0xfff0000000000000,
  0x7ff8000000000000, 0xfff0000000000001, 0x1, 0xffefffffffffffff].all
  (fun n => checkF64 (BitVec.ofNat 64 n))

end Silmaril.Wasm.Wax.Full.LexInt.NumModule.Tests
