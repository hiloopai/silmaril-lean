module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeExprParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreePipeline.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeExprParse

/-! # Production parse-back of every rendered constant tree, given the receiver lemma

This is the whole-`CTree` step toward `Task.parseCTree` (item 3 of the plan on #8735). It is the
`CTree` analogue of `OpTreeParse.expr_opTree_kinds` and `OpTreeModuleParse`, for the token model
`LexInt.ctreeKinds` of the actual rendering, constants included.

**The precedence theorem** (`expr_ctreeKinds`). Production `Parse.expr` at minimum level `p` reads
`ctreeKinds p c` and returns `c.wax` up to locations.
* It covers every integer type and every constant tree: all fifteen operators with their levels
  and left associativity, the renderer's parentheses, and rotations as `.rotl(…)` / `.rotr(…)`.
  Leaves are parameters and constants of every bit pattern, in the four printed shapes of
  `CTreeLeafParse.operand_leafKinds`. Rotation receivers that are constants are printed as
  `recvKinds`.
* Locations and the suffix after the follower `u` are arbitrary. `u` must satisfy `Stops p u`,
  and the level must satisfy `p ≤ 13`. The renderer's levels (`pStmt`, `pAssign`, operator
  levels and `pPostfix`) all do.
* The fuel is `n + 16 * c.csize + 16`, for every `n`.

**The module** (`parseTokens_ctree_of`, `parseCTree_of`). Every token array whose kinds are
`LexInt.ctreeModKinds t c` parses, through production `parseTokens`, to `ctreeAst t c` up to
locations. The two-parameter header, braces and end of file are `BoundBodyParse`'s
`parseTokens_boundBody`. The body is the single expression statement `c;`, which uses
`StmtListParse`. Its fuel `16 * c.csize + 18` is within the module's budget, because the tree's
tokens are part of the input.

**The one premise.** `RecvOK t` (`CTreeExprParse.Defs`) is the constant rotation receiver lemma.
It is word for word the statement of `CTreeRecvParse.operand_recvKinds` in #9050, which the parser
lane owns and which is not yet on `main`. Until it lands, every theorem here is conditional on
it, and `Task.parseCTree` is **not** discharged. Once it lands, `parseCTree_of` applied to it
closes `Task.parseCTree t c` for every `t` and `c`.

**Not covered.** Lexing (`LexInt.renderLex_ctree` is separate), lowering (`Task.lowerCTree`),
name resolution and bytes. No production parser, lexer or renderer is changed, and the grammar
is not reduced.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeExprParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

/-- **The precedence theorem** for constant trees, given the receiver lemma. -/
theorem expr_ctreeKinds {t : Silmaril.Wasm.IntType} (hrecv : RecvOK t) {ts : Array LToken}
    (c : CTree t) (n p : Nat) (u : Token) (r : List Token) (i : Nat) (hp : p ≤ 13)
    (h : (KL ts).drop i = ctreeKinds p c ++ u :: r) (hu : Stops p u) :
    ∃ x k, frun (expr ts (n + 16 * c.csize + 16) p false) i =
        .ok ((x, k), i + (ctreeKinds p c).length) ∧
      relocInstr Loc.dummy x = c.wax ∧ (k = .plain ∨ k = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeExprParse.frun_expr_ctree hrecv c.csize c
    (le_refl _) n p u r i hp h hu

/-- The module tokens are the two-parameter `run` module around the statement `c;`. -/
theorem ctreeModKinds_eq (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ctreeModKinds t c = boundModKinds t (ctreeKinds 0 c ++ [.semi]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeExprParse.ctreeModKinds_eq t c

/-- **The constant-tree module parses back, up to locations**, given the receiver lemma. -/
theorem parseTokens_ctree_of {t : Silmaril.Wasm.IntType} (hrecv : RecvOK t) {ts : Array LToken}
    (c : CTree t) (h : ts.toList.map (·.tok) = ctreeModKinds t c) :
    ∃ p, parseTokens ts = .ok p ∧ SameUpToLoc p (ctreeAst t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeExprParse.parseTokens_ctree hrecv c h

/-- `Task.parseCTree t c`, given the receiver lemma. -/
theorem parseCTree_of {t : Silmaril.Wasm.IntType} (hrecv : RecvOK t) (c : CTree t) :
    Task.parseCTree t c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeExprParse.parseCTree_of hrecv c

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeExprParse
