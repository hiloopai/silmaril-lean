module

public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.OpTree

/-! # Render → lex for operator trees

For every operator tree `e` and every precedence `p`:

* `render_opTree`: the production renderer prints `OpTree.wax e` at precedence `p`, at any
  indentation, as exactly `opText p e`;
* `seg_opTree`: wherever `opText p e` occurs in a decoded source, followed by a space, `)`, `.`
  or `;` (`ExprFollow`), production `Lex.run` reads it as one run segment whose token kinds are
  `OpTree.kinds p e`.

The four followers are those of this tree template. Other Wax expressions and other rendered
contexts are not covered. The segment ends exactly where the text ends. Locations are left free. Longest match is checked
token by token, against the scalar that really follows each token: a subtree starts with `x` or
`(`, an operator spelling is followed by a space, and a subtree is followed by a space, `.`, `)`
or the scalar after the whole expression. The step count is existential and bounded by the
text's length (`RunSeg`), so the fuel for a whole `lex` follows. These are the lexer facts
that a module-level composition with the token parser (`OpTreeParse.Thms`) needs.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Render:** the production renderer prints a tree as `opText`. -/
theorem render_opTree (n p : Nat) (e : OpTree) :
    Render.expr n p e.wax = .ok (String.ofList (opText p e)) :=
  Proofs.Wasm.Wax.Full.LexInt.OpTree.render_opTree n e p

/-- **Lex:** the rendered text is read as the tree's token kinds, at any position, when it is
followed by one of the four `ExprFollow` scalars (a space, `)`, `.` or `;`). -/
theorem seg_opTree (e : OpTree) (p : Nat) {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ opText p e ++ c :: post) (hc : ExprFollow c) :
    ∃ n, RunSeg src pre.length (pre.length + (opText p e).length) n (e.kinds p) :=
  Proofs.Wasm.Wax.Full.LexInt.OpTree.seg_opTree e p h hc

end Silmaril.Wasm.Wax.Full.LexInt
