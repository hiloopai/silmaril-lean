module

import Silmaril.Wasm.Wax.Full.LexInt.Lit.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.Lit.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # Rendered constant leaves against the production renderer and lexer (executable evidence)

`#guard` runs in the interpreter, not the kernel. On sample bit patterns of both widths
(zero, small, both extremes, negatives) and precedences 0, 2, 9 and 13, these check that
`Render.expr` prints `leafText`, and that production `lex` of the text before each allowed
follower yields `leafKinds`. The last guard is a bare-text lexer counterexample for the excluded
follower: the text `5.rotl` lexes as the float `5.`. It checks the grammar on that text only, not
how the renderer prints a complete method receiver. The theorems are in `LexInt.Lit.Thms`. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.Lit.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param

def c32 : List (BitVec 32) := [0, 7, 1234, 2147483647, BitVec.intMin 32, -1, -5]
def c64 : List (BitVec 64) := [0, 3, 9223372036854775807, BitVec.intMin 64, -1, -42]

def renders (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width) : Bool :=
  match Render.expr 0 p (litWax t b) with
  | .ok s => s.toList == leafText t p b
  | .error _ => false

def followTok : Char → Token
  | ' ' => .eof | ')' => .rparen | '.' => .dot | _ => .semi

def lexes (t : Silmaril.Wasm.IntType) (p : Nat) (b : BitVec t.width) (c : Char) : Bool :=
  match lex (String.ofList (leafText t p b ++ [c])).toUTF8 with
  | .ok ts => ts.toList.map (·.tok) ==
      leafKinds t p b ++ (if c == ' ' then [] else [followTok c]) ++ [.eof]
  | .error _ => false

def ok (t : Silmaril.Wasm.IntType) (b : BitVec t.width) : Bool :=
  [0, 2, 9, 13].all fun p => renders t p b &&
    [' ', ')', ';'].all (lexes t p b) && (!(leafParen t p b) || lexes t p b '.')

#guard c32.all (ok .i32)
#guard c64.all (ok .i64)
#guard match lex "5.rotl".toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == [.float "5.", .ident "rotl", .eof]
  | .error _ => false

end Silmaril.Wasm.Wax.Full.LexInt.Lit.Tests
