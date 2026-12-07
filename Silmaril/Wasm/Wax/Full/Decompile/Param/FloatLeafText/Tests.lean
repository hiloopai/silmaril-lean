module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The theorems' content on concrete patterns: render gives `fleafText`, and `lex` of it before
`.` (parenthesized) or `;` gives `fleafKinds`. -/
def check (t : Silmaril.Wasm.FloatType) (p : Nat) (b : BitVec t.width) : Bool :=
  Render.expr 0 p (floatWax t b) == .ok (String.ofList (fleafText t p b)) &&
  let follow := if fleafParen t p b then ".x;" else ";"
  match lex (String.ofList (fleafText t p b) ++ follow).toUTF8 with
  | .ok ts => (ts.toList.map (·.tok)).take (fleafKinds t p b).length == fleafKinds t p b
  | .error _ => false

def f64s : List (BitVec 64) :=
  [0x0, 0x8000000000000000, 0x1, 0x800FFFFFFFFFFFFF, 0x3FF8000000000000, 0xC00921FB54442D18,
   0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF0000000000001]

def f32s : List (BitVec 32) :=
  [0x0, 0x80000000, 0x1, 0x807FFFFF, 0x3FC00000, 0xC0490FDB, 0x7F800000, 0xFF800000,
   0x7FC00000, 0xFF800001]

#guard [0, 12, 13, Render.pPostfix].all fun p => f64s.all fun b => check .f64 p b
#guard [0, 13].all fun p => f32s.all fun b => check .f32 p b

/-- `seg_frecv_dot`'s content on concrete patterns: a receiver at `pPostfix`, then `.min(x_0)`. -/
def recvDot (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) : Bool :=
  match lex (String.ofList (fleafText t Render.pPostfix b) ++ ".min(x_0);").toUTF8 with
  | .ok ts => (ts.toList.map (·.tok)).take ((fleafKinds t Render.pPostfix b).length + 1) ==
      fleafKinds t Render.pPostfix b ++ [.dot]
  | .error _ => false

#guard f64s.all (recvDot .f64) && f32s.all (recvDot .f32)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText.Tests
