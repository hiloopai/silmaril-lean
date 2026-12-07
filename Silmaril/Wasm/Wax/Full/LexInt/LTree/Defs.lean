module

public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeParse.Defs

@[expose] public section

/-! # The rendered text of an operator tree over any local

`ltext p c` is `opText` for `LTree N`: a leaf is the local name `x_k` for any `k`. Its other cases
are those of `opText`, with the same spellings (`binSpell`, `rotName`) and parenthesization. -/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The rendered text of a tree at precedence `p`. -/
def ltext {N : Nat} : Nat → LTree N → List Char
  | _, .local k => (Decompile.Convert.localName k.val).toList
  | p, .bin o a b =>
    let body := if isRot o then
        ltext 13 a ++ '.' :: (rotName o).toList ++ '(' :: ltext 2 b ++ [')']
      else ltext (binLvl o) a ++ ' ' :: (binSpell o).toList ++ ' ' :: ltext (binLvl o + 1) b
    if binLvl o < p then '(' :: (body ++ [')']) else body

end Silmaril.Wasm.Wax.Full.LexInt
