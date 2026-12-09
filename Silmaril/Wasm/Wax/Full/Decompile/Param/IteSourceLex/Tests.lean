module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLex.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLex.Thms

/-! # Executable regression tests: render and lex the shared `if` model's source

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* Production `Render.render (iAst …)` returns `iModText …` on samples, including a condition
  that starts with a block, a branch that needs statement parentheses, and rotations.
* The production lexer's kinds on that text are `boundModKinds .i32 (iStmtKinds … ++ [.semi])`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLexTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.LexInt

def renders (c a b : BTree) : Bool :=
  (Render.render (iAst c a b)).toOption == some (iModText c a b)

def lexes (c a b : BTree) : Bool :=
  ((lex (iModText c a b).toUTF8).toOption.map fun ts => ts.toList.map (·.tok)) ==
    some (boundModKinds .i32 (iStmtKinds c a b ++ [.semi]))

def cBlk : BTree := .bin .add (.blk (.local 0)) (.local 1)
def aSwb : BTree := .bin .add (.blk (.local 0)) (.local 1)
def cBin : BTree := .bin .mul (.bin .add (.local 0) (.local 1)) (.local 1)
def cRot : BTree := .bin .rotl (.local 0) (.bin .add (.local 1) (.local 0))

#guard renders (.local 0) (.blk (.local 1)) (.local 0)
#guard renders cBlk aSwb (.local 0)
#guard renders cBin (.local 1) (.blk (.blk (.local 0)))

#guard lexes (.local 0) (.blk (.local 1)) (.local 0)
#guard lexes cBlk aSwb (.local 0)
#guard lexes cBin (.local 1) (.blk (.blk (.local 0)))

#guard renders cRot (.bin .rotr (.local 1) (.local 0)) (.local 0)
#guard lexes cRot (.bin .rotr (.local 1) (.local 0)) (.local 0)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLexTests
