module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprTailKind.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprStopExt

/-! # Expressions ending at a block delimiter (token level)

The production operator loop `ExprTailKind.frun_exprTail_items_any` (#9433) reads an operator
chain up to a final token `u` with `Stops p u`. An `if` condition, however, ends at `=>` (and a
`while` condition or an untyped `if` condition at `{`). `Stops` does not include those, so no
existing chain theorem reads `C` in `if C => T { … }`. This topic adds that, with no change to the
parser. Production `exprTail` already stops at `=>`, `{` and `else` at every level.

* `StopsExt p u` (`Defs`): `Stops p u ∨ u ∈ [.fatarrow, .lbrace, .else_]`. It comes with
  `stopsExt_of_stops`, `stopsExt_delim` (the three delimiters stop at every level) and
  `stopsExt_mono`.
* `exprTail_stopsExt`: at a `StopsExt mp u` token, `exprTail ts (n + 1) mp false s lhs k`
  returns `(lhs, k)` without moving the cursor.
  * **Mode:** `false`. That is the mode in which `expr` is called for an `if` condition and for
    operands.
  * **Level:** any `mp`. **Kind:** any `k`. **Suffix after `u`:** arbitrary. **Fuel:** `n + 1`.
* `ChainOkExt`: `ExprLoop.ChainOk` with `StopsExt` in place of `Stops`. It comes with
  `chainOkExt_of_chainOk`, `chainOkExt_append` and `chainOkExt_mono`.
* `frun_exprTail_items_any_ext`: the operator loop of `frun_exprTail_items_any` ending at a
  `StopsExt p u` token. The operand hypothesis `IH` takes a `StopsExt` follower, and the
  call-argument step uses it at `)` and `,`. The fuel is the same, `N + 1 + 1`, and the result is
  the same: the instruction is the fold of the items over the left operand, at the same cursor,
  with kind `.plain` or `.call`.

**Intended use.** A tree family's whole-expression claim (for example `EBlockParse.ExprClaim`)
restated with `StopsExt` reads an `if` condition up to `=>`. That restatement and the `if`
composition belong to the lanes that own those families and the model. They are not here.

**Bounds.** Token level only. There is no lexer, render or text statement, and no change to
parser behaviour. The proofs follow `ExprLoop.items_loop` and `frun_exprTail_items_any` with the
stop predicate widened. They reuse `ExprTailKind.argSeq_of_any` and the merged stop lemmas
(`CTreeLeafParse.exprTail_stops_at`, `BlockParse.exprTail_fatarrow` and `exprTail_lbrace`,
`BlockOperandParse.exprTail_else`) read-only.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

/-- A `Stops` token is a `StopsExt` token. -/
theorem stopsExt_of_stops {p : Nat} {u : Token} (h : Stops p u) : StopsExt p u :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExprStopExt.stopsExt_of_stops h

/-- `=>`, `{` and `else` are `StopsExt` tokens at every level. -/
theorem stopsExt_delim {u : Token} (h : u ∈ [.fatarrow, .lbrace, .else_]) (p : Nat) :
    StopsExt p u :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExprStopExt.stopsExt_delim h p

/-- `StopsExt` is monotone in the level. -/
theorem stopsExt_mono {p q : Nat} {u : Token} (hpq : p ≤ q) (h : StopsExt p u) :
    StopsExt q u :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExprStopExt.stopsExt_mono hpq h

/-- **`exprTail` stops at a `StopsExt` token**, at any level and kind, keeping its input. -/
theorem exprTail_stopsExt {ts : Array LToken} {i n mp s : Nat} {lhs : Instr Loc} {k : Kind}
    {u : Token} {r : List Token} (h : (KL ts).drop i = u :: r) (hu : StopsExt mp u) :
    frun (exprTail ts (n + 1) mp false s lhs k) i = .ok ((lhs, k), i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExprStopExt.frun_exprTail_stopsExt h hu

variable {α : Type}

/-- `ChainOk` gives `ChainOkExt`. -/
theorem chainOkExt_of_chainOk (K : Nat → α → List Token) (p : Nat) (u : Token)
    (xs : List (Item α)) (h : ChainOk K p u xs) :
    ChainOkExt K p u xs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExprStopExt.chainOkExt_of_chainOk K p u xs h

/-- **The operator loop ending at a `StopsExt` token**, with operands at any reported kind. -/
theorem frun_exprTail_items_any_ext {ts : Array LToken} (K : Nat → α → List Token)
    (W : α → Instr Loc) (hK2 : ∀ b, K 2 b = K 0 b)
    (hArg : ∀ {m i : Nat} {b : α} {rest : List Token} {x : Instr Loc} {k : Kind},
      (KL ts).drop i = K 0 b ++ .rparen :: rest →
      frun (expr ts m 0 false) i = .ok ((x, k), i + (K 0 b).length) →
      frun (argList ts (m + 1)) i = .ok ([x], i + (K 0 b).length + 1))
    (G : α → Prop) (N : Nat)
    (IH : ∀ b, G b → ∀ c p' v rest i, p' ≤ 13 → (KL ts).drop i = K p' b ++ v :: rest →
      StopsExt p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (K p' b).length) ∧
        relocInstr Loc.dummy x = W b)
    (p s : Nat) (lhs : Instr Loc) (k : Kind) (items : List (Item α)) (u : Token)
    (r : List Token) (i : Nat) (h : (KL ts).drop i = items.flatMap (Item.kinds K) ++ u :: r)
    (hc : ChainOkExt K p u items)
    (hu : StopsExt p u)
    (hG : ∀ it ∈ items, ∀ b ∈ it.trees, G b) (hk : k = .plain ∨ k = .call) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + (items.flatMap (Item.kinds K)).length) ∧
      relocInstr Loc.dummy x = items.foldl (Item.apply W) (relocInstr Loc.dummy lhs) ∧
      (k' = .plain ∨ k' = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExprStopExt.frun_exprTail_items_any_ext K W hK2 hArg G N
    IH p s lhs k items u r i h hc hu hG hk

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt
