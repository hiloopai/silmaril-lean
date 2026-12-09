module

public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockOperandParse

/-! # A block instruction in operand position

Production prints a block used as an operand (`ETree`) without its own parentheses:
`(do i32 { x_0; } + x_1)`, `x_1 + do i32 { x_0; }`, `if x_0 => i32 { … } else { … }`. It reaches
the expression parser through `operand`'s fall-through branch.

* `operand_block`: when the next token starts a block instruction (`startsBlockInstr`), production
  `operand ts (n + 1)` returns exactly what `blockInstr ts n` returns, tagged `.block`.
* `exprTail_kind`: production `exprTail` does not depend on the left operand's kind. If
  `exprTail` from `(lhs, k₀)` returns `(y, _)` at position `j`, then from `(lhs, k)` it returns
  `(y, k'')` at the same `j`, for some kind `k''`.
  * The instruction and the position are identical.
  * Only the reported kind can differ: a tail with no step returns its input kind, and every
    operator or postfix step sets `.plain` or `.call` regardless of the input.
  * So every existing `exprTail` result stated for a `.plain` left operand (for example
    `ExprLoop.frun_exprTail_items`) transfers to a `.block` one.
* `exprTail_else`: `exprTail` stops at `else`, with the input kind. The other `ETree` stop tokens
  are already covered: `;`, `)`, `]`, `}`, `,` and lower-precedence operators by
  `CTreeLeafParse.exprTail_stops_at`, and `=>` and `{` by `BlockParse.exprTail_fatarrow` and
  `exprTail_lbrace`. All hold at any kind.

No production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BlockOperandParse

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **A block in operand position** is read by `operand`'s fall-through, tagged `.block`. -/
theorem operand_block {ts : Array LToken} {i n j : Nat} {u : Token} {r : List Token}
    {b : Instr Loc} (h : (KL ts).drop i = u :: r) (hu : startsBlockInstr u = true)
    (hb : frun (blockInstr ts n) i = .ok (b, j)) :
    frun (operand ts (n + 1)) i = .ok ((b, .block), j) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockOperandParse.frun_operand_block h hu hb

/-- **`exprTail` is independent of the left operand's kind**, up to the reported kind. -/
theorem exprTail_kind {ts : Array LToken} {n p s i j : Nat} {lhs y : Instr Loc} {k₀ k' : Kind}
    (h : frun (exprTail ts (n + 1) p false s lhs k₀) i = .ok ((y, k'), j)) (k : Kind) :
    ∃ k'', frun (exprTail ts (n + 1) p false s lhs k) i = .ok ((y, k''), j) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockOperandParse.exprTail_kind h k

/-- `exprTail` stops at `else`, at any minimum level and kind. -/
theorem exprTail_else {ts : Array LToken} {i n mp s : Nat} {lhs : Instr Loc} {k : Kind}
    {r : List Token} (h : (KL ts).drop i = .else_ :: r) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockOperandParse.frun_exprTail_else h

end Silmaril.Wasm.Wax.Full.Decompile.Param.BlockOperandParse
