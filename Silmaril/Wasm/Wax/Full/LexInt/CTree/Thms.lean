module

public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.CTree

/-! # Lex an operator tree with constant leaves

For every integer type `t`, every tree `c : CTree t` and every precedence `p`:

* `seg_recv`: the parenthesized constant receiver `recvText t b`, followed by `.`, is read by
  production `Lex.run` as `recvKinds t b`. This holds for both widths and every bit pattern,
  including the non-negative `i32` receiver `(ds)`;
* `seg_ctree`: wherever the shared text model `CTree.text p c` (#8687) occurs, followed by a
  `CTreeFollow` scalar, production `Lex.run` reads it as one run segment of kinds
  `ctreeKinds p c`.

`CTreeFollow` is one of the four expression followers (a space, `)`, `.`, `;`). `.` is allowed
only when the text does not end in the digit of an unparenthesized literal (`ctreeEndsDigit`):
the text `5.` lexes as a float. Inside a tree this always holds, because receivers are
parenthesized or end in an identifier or `)`.

`ctreeKinds_toC` shows the token model is `OpTree.kinds` on the constant-free trees, just as
#8687's `text_toC` shows the text model is `opText` there.

This is lexing only. It makes no parser claim, no module claim, and no full read-back claim. With
#8687's `render_ctree`, production render of `c.wax` is `c.text p`, so these theorems are about
the production text.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Lex a constant receiver** before `.`. -/
theorem seg_recv (t : Silmaril.Wasm.IntType) (b : BitVec t.width) {src : LexSource}
    {pre post : List Char} (h : src.chars.toList = pre ++ recvText t b ++ '.' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (recvText t b).length) n (recvKinds t b) :=
  Proofs.Wasm.Wax.Full.LexInt.CTree.seg_recv t b h

/-- **Lex a constant tree** before a `CTreeFollow` scalar. -/
theorem seg_ctree {t : Silmaril.Wasm.IntType} (c : CTree t) (p : Nat) {src : LexSource}
    {pre post : List Char} {ch : Char} (h : src.chars.toList = pre ++ c.text p ++ ch :: post)
    (hc : CTreeFollow p c ch) :
    ∃ n, RunSeg src pre.length (pre.length + (c.text p).length) n (ctreeKinds p c) :=
  Proofs.Wasm.Wax.Full.LexInt.CTree.seg_ctree c p h hc

/-- On constant-free trees the token model is `OpTree.kinds`. -/
theorem ctreeKinds_toC {t : Silmaril.Wasm.IntType} (e : OpTree) (p : Nat) :
    ctreeKinds p (e.toC : CTree t) = e.kinds p :=
  Proofs.Wasm.Wax.Full.LexInt.CTree.kinds_toC e p

end Silmaril.Wasm.Wax.Full.LexInt
