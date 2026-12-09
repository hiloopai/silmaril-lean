module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs

@[expose] public section

/-! # Token kinds of operator trees over any local

`LTree.kinds p c` is the token sequence the renderer and lexer produce for `c` printed at
precedence `p`. It is `OpTree.kinds` with a leaf `x_k` for any local `k`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse

/-- Token kinds of a tree printed at precedence `p`. -/
def LTree.kinds {n : Nat} : Nat → LTree n → List Token
  | _, .local k => [.ident (Convert.localName k.val)]
  | p, .bin o a b =>
    let body := if isRot o then
        a.kinds 13 ++ [.dot, .ident (rotName o), .lparen] ++ b.kinds 2 ++ [.rparen]
      else a.kinds (binLvl o) ++ binTok o :: b.kinds (binLvl o + 1)
    if binLvl o < p then .lparen :: (body ++ [.rparen]) else body

/-- The number of nodes and leaves of a tree. -/
def LTree.size {n : Nat} : LTree n → Nat
  | .local _ => 1
  | .bin _ a b => a.size + b.size + 1

end Silmaril.Wasm.Wax.Full.Decompile.Param
