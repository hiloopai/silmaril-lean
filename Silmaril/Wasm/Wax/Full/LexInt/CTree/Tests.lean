module

import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # Constant trees against the production lexer (executable evidence)

`#guard` runs in the interpreter, not the kernel. Over every tree of depth at most 1 on a sample of
leaves (both parameters, and constants including `0`, both extremes and negatives) and every
operator, at both widths and precedences 0, 2 and 13, these check two things. First, production
`lex` of `CTree.text p c` before `;` yields `ctreeKinds p c`. Second, in one direction only:
whenever `ctreeEndsDigit p c` is false (the text does not end in a bare literal's digit), the text
before `.` lexes to `ctreeKinds p c` then `.dot`. The converse is not checked on the sample. A
single example shows the exclusion is needed: the bare literal `5` before `.` does not lex to
`.int "5"` then `.dot`. The theorems are in `LexInt.CTree.Thms`. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.CTree.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param

def ops : List Silmaril.Wasm.IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

def leaves32 : List (CTree .i32) :=
  [.param 0, .param 1, .lit 0, .lit 5, .lit (BitVec.intMin 32), .lit (-1), .lit 2147483647]
def leaves64 : List (CTree .i64) :=
  [.param 0, .lit 3, .lit (BitVec.intMin 64), .lit (-42)]

def trees {t : Silmaril.Wasm.IntType} (ls : List (CTree t)) : List (CTree t) :=
  ls ++ ops.flatMap fun o => ls.flatMap fun a => ls.map fun b => .bin o a b

def lexKinds (s : List Char) : Option (List Token) :=
  match lex (String.ofList s).toUTF8 with
  | .ok ts => some (ts.toList.map (·.tok))
  | .error _ => none

def ok {t : Silmaril.Wasm.IntType} (c : CTree t) : Bool :=
  [0, 2, 13].all fun p =>
    lexKinds (c.text p ++ [';']) == some (ctreeKinds p c ++ [.semi, .eof]) &&
    (ctreeEndsDigit p c || lexKinds (c.text p ++ ['.']) == some (ctreeKinds p c ++ [.dot, .eof]))

#guard (trees leaves32).all ok
#guard (trees leaves64).all ok
-- the single excluded example: the bare literal `5` before `.` does not lex to its kinds
#guard lexKinds ((CTree.lit 5 : CTree .i32).text 0 ++ ['.']) != some [.int "5", .dot, .eof]

end Silmaril.Wasm.Wax.Full.LexInt.CTree.Tests
