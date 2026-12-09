module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCExprParse

/-! # Expressions composing operators and calls: the production parser cursor (token level)

`CExpr` (`Defs`) composes generated names, callee names, every integer binary operator (rotations
as `a.rotl(b)`), calls `f_j(a₁, …, aₖ)` with **any `CExpr` arguments**, empty calls `f_j()`,
and integer literals of every `i32`/`i64` bit pattern.
So calls sit inside operator chains, operators inside call arguments, and both nest to any
depth. An empty call is a leaf anywhere: an operand, a rotation receiver or argument, or a call
argument, and so is a literal (a literal receiver prints as `recvKinds`, e.g. `(5).rotl(x)`).

* **`frun_expr_c`**: production `expr ts (n + 64 * e.size) p false` reads exactly `e.kinds p`
  before any follower `u` with `Stops p u`, at **every** level `p`. It returns an instruction
  relocating to `e.wax`, of kind `.plain` or `.call`.
  * Any cursor, suffix and token locations.
  * **Fuel:** from the size only; `n` is free, with no caller cap.

**Proof.** The proof is strong induction on `size`, through the shared operator loop
(`ExprTailKind.frun_exprTail_items_any`):
* An expression at level `p` splits into a primary (a name, a callee name, an empty call, a
  literal or a parenthesized operator) and loop items.
* A literal primary is read by the merged `CTreeLeafParse.operand_leafKinds`, or by
  `CTreeRecvParse.operand_recvKinds` as a rotation receiver (level `14`, `CExpr.rlvl`). An
  unparenthesized literal is followed only by a stop token or a non-rotation operator
  (`split_lit_first`), which is what the leaf operand needs.
* The token-head fact is narrowed to what `argList` needs: no `:` as an argument's second token.
  An `i64` literal prints `(5 : i64)`, so `:` can occur inside an argument.
* An empty-call primary `f_j()` is the name `f_j`, then the loop's first step over `( )`, where
  `argList` reads the empty list. The remaining iterations run the shared `ExprLoop.items_loop`
  (`ExprTailNil.frun_exprTail_nil_items`). The shared loop has no empty-call item and is not
  edited.
* Operator operands are `binI` items. A rotation is `getI` then `callI`. A call's argument list
  is one `callL` item, its arguments read by the claim itself (`ArgListParse` inside the loop).
* The token facts (no `:` anywhere, heads, level independence below the operators) and the chain
  condition are proved for the family.
* The structure follows `EBlockParse` (#9515) and reuses its loop-side helpers read-only. No
  `EBlock` file is changed.

**Bounds.**
* Token level only: there is no lexer or render statement here. The text level and a `StmtRT`
  instance are separate.
* Integer literals only, no float, boolean or string literals. No blocks (`BTree` covers them).
* No call of a call result, `f()()`, and no labelled arguments.
* This is a source parse, not name resolution: callees and names are only spelled and re-read.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **Expressions composing operators and calls** are read by production `expr` at every level,
before any `Stops` follower, at a fuel linear in their size. -/
theorem frun_expr_c {ts : Array LToken} (e : CExpr) (n p : Nat) (u : Token) (r : List Token)
    (i : Nat) (h : (KL ts).drop i = e.kinds p ++ u :: r) (hu : Stops p u) :
    ∃ x k, frun (expr ts (n + 64 * e.size) p false) i = .ok ((x, k), i + (e.kinds p).length) ∧
      relocInstr Loc.dummy x = e.wax ∧ (k = .plain ∨ k = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CExprParse.frun_expr_c e n p u r i h hu

end Silmaril.Wasm.Wax.Full.Decompile.Param.CExprParse
