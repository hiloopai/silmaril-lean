module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLines.Defs

@[expose] public section

/-! # An explicit one-function model: a `BTree` condition, then one value `if`

`iteTopTcode t c a b` is an explicitly specified lowered body:
* the text code of the condition tree `c` (`btTcode`);
* then one unlabelled value `if` whose then-branch is `a`'s code and whose else-branch is `b`'s.

Both branches are `BTree` code, so neither is empty. `iteTopCode t c a b` is the Core code it
should read back as: `c`'s code, then `if (result T)` around `a`'s and `b`'s code.
`iteTopToks t c a b` is its WAT tokens.

This is a **target model**. Nothing here says that production Wax lowering produces it.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding

/-- The lowered body: the condition, then one value `if`. -/
def iteTopTcode (t : Silmaril.Wasm.IntType) (c a b : BTree) : List Target.TInstr :=
  btTcode t c ++ [valIf t (btTcode t a) (btTcode t b)]

/-- Its Core code. -/
def iteTopCode (t : Silmaril.Wasm.IntType) (c a b : BTree) : List Silmaril.Wasm.Instr :=
  (c.toE t).code ++ [.if_ (.value (.num (.int t))) (a.toE t).code (b.toE t).code]

/-- Its WAT tokens. -/
def iteTopToks (t : Silmaril.Wasm.IntType) (c a b : BTree) : List SExp :=
  btToks t c ++ (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
    (btToks t a ++ .atom (.sym "else") :: (btToks t b ++ [.atom (.sym "end")])))

end Silmaril.Wasm.Wax.Full.Decompile.Param
