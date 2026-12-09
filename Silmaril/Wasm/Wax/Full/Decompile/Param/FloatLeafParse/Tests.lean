module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Render `floatWax t b` at level `p`, then lex it with a trailing `;`. Check two things: the
lexer gives exactly `fleafKinds t p b`, and production `operand`, run on the lexed tokens (real
locations), reads back `floatWax t b` and stops before the `;`. -/
def leafCheck (t : Silmaril.Wasm.FloatType) (p : Nat) (b : BitVec t.width) : Bool :=
  match Render.expr 0 p (floatWax t b) with
  | .error _ => false
  | .ok s =>
    match lex (s ++ " ;").toUTF8 with
    | .error _ => false
    | .ok ts =>
      ts.toList.map (·.tok) == fleafKinds t p b ++ [.semi, .eof] &&
      match (Parse.operand ts 8).run 0 with
      | .ok ((x, .plain), j) => j == (fleafKinds t p b).length &&
          relocInstr Loc.dummy x == floatWax t b
      | _ => false

/-- One bit pattern per value class, with both signs where the class has them. -/
def f64s : List (BitVec 64) :=
  [0x0000000000000000, 0x8000000000000000,                   -- ±0
   0x0000000000000001, 0x800FFFFFFFFFFFFF,                   -- subnormal
   0x3FF8000000000000, 0xC00921FB54442D18, 0x7FEFFFFFFFFFFFFF, -- normal
   0x7FF0000000000000, 0xFFF0000000000000,                   -- ±inf
   0x7FF8000000000000, 0xFFF0000000000001, 0x7FF0000000000001] -- NaN, payloads

def f32s : List (BitVec 32) :=
  [0x00000000, 0x80000000, 0x00000001, 0x807FFFFF, 0x3FC00000, 0xC0490FDB, 0x7F7FFFFF,
   0x7F800000, 0xFF800000, 0x7FC00000, 0xFF800001, 0x7F800001]

def levels : List Nat := [0, 2, 12, 13, 14, Render.pPostfix]

#guard levels.all fun p => f64s.all fun b => leafCheck .f64 p b
#guard levels.all fun p => f32s.all fun b => leafCheck .f32 p b

-- The parenthesization rule is the renderer's: negative `f64` from level 13 up.
#guard fleafParen .f64 13 0xBFF8000000000000 && !fleafParen .f64 12 0xBFF8000000000000 &&
  !fleafParen .f64 14 0x3FF8000000000000

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Tests
