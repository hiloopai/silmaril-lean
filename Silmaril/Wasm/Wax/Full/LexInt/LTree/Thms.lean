module

public import Silmaril.Wasm.Wax.Full.LexInt.LTree.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.LTree

@[expose] public section

/-! # Render and lex an operator tree over any local

`render_opTree` and `seg_opTree` for `LTree N`, whose leaves are any local `x_k`:
* `render_ltree`: the production renderer prints `LTree.wax c` at precedence `p` as `ltext p c`;
* `seg_ltree`: production `Lex.run` reads `ltext p c`, at any position, as `LTree.kinds p c`,
  when it is followed by one of the `ExprFollow` scalars (a space, `)`, `.` or `;`). -/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Render:** the production renderer prints a tree as `ltext`. -/
theorem render_ltree {N : Nat} (n p : Nat) (c : LTree N) :
    Render.expr n p c.wax = .ok (String.ofList (ltext p c)) :=
  Proofs.Wasm.Wax.Full.LexInt.LTree.render_ltree n c p

/-- **Lex:** the rendered text is read as the tree's token kinds before an `ExprFollow` scalar. -/
theorem seg_ltree {N : Nat} (c : LTree N) (p : Nat) {src : LexSource} {pre post : List Char}
    {ch : Char} (h : src.chars.toList = pre ++ ltext p c ++ ch :: post) (hc : ExprFollow ch) :
    ∃ n, RunSeg src pre.length (pre.length + (ltext p c).length) n (c.kinds p) :=
  Proofs.Wasm.Wax.Full.LexInt.LTree.seg_ltree c p h hc

end Silmaril.Wasm.Wax.Full.LexInt
