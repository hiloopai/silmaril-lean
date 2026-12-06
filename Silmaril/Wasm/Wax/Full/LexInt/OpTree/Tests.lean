module

import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # Rendered operator trees against the production renderer and lexer (executable evidence)

`#guard` runs in the interpreter, not the kernel. On sample trees covering every operator, both
signednesses, rotations and the parenthesization cases, these check that `Render.expr` prints
`opText`, and that production `lex` of the text followed by `;` yields `OpTree.kinds`. The
theorems for every tree are in `LexInt.OpTree.Thms`. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.OpTree.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm (IntBinOp Signedness)

def x0 : OpTree := .param 0
def x1 : OpTree := .param 1

def ops : List IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

/-- Trees: every operator at the root, and every pair nested on both sides. -/
def samples : List OpTree :=
  ops.map (fun o => .bin o x0 x1) ++
    ops.flatMap fun o => ops.flatMap fun o' =>
      [.bin o (.bin o' x0 x1) x1, .bin o x0 (.bin o' x1 x0)]

def renders (p : Nat) (e : OpTree) : Bool :=
  match Render.expr 0 p e.wax with
  | .ok s => s.toList == opText p e
  | .error _ => false

def lexes (p : Nat) (e : OpTree) : Bool :=
  match lex (String.ofList (opText p e ++ [';'])).toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == e.kinds p ++ [.semi, .eof]
  | .error _ => false

#guard samples.length = 465
#guard samples.all fun e => [0, 2, 9, 13].all fun p => renders p e
#guard samples.all fun e => [0, 2, 9, 13].all fun p => lexes p e

end Silmaril.Wasm.Wax.Full.LexInt.OpTree.Tests
