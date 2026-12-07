module

public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprLoop
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamExprTailKind

/-! # `exprTail` keeps its reported kind once it takes a step

`BlockOperandParse.exprTail_kind` (#9429) fixes the instruction and the cursor of an `exprTail` run
from a left operand of any kind, but only says that *some* kind is reported. This is the sharper
form needed for block-headed operator chains such as `x_0 + do i32 { … } * x_1`:

* `exprTail_kind_step`: suppose `exprTail` from `(lhs, k₀)` returns `(y, k')` at `j`. Then from
  `(lhs, k)`, for any `k`, either
  * it returns exactly `(y, k')` at `j` (same instruction, kind and cursor), or
  * no step was taken: `j = i`, `y = lhs`, `k' = k₀`, and the run from `(lhs, k)` returns
    `(lhs, k)` at `i`.

  So whenever the tail consumes a token (`j ≠ i`), the reported kind is the same for every input
  kind. A `.plain`/`.call` result proved for a `.plain` left operand (for example by
  `ExprLoop.frun_exprTail_items`) holds verbatim for a `.block` one.

* `frun_exprTail_items_any`: `ExprLoop.frun_exprTail_items` with an operand hypothesis `IH` at
  **any** reported kind. The original asks every operand parse to report `.plain` or `.call`; its
  proof never uses that, so a bare block operand (`x_0 + do i32 { … }`) is now admitted.
* `frun_exprTail_items_anyk`: the same at any left-operand kind `k` as well. The reported kind is
  `.plain`, `.call`, or `k` itself when the tail takes no step.

The proof adds one fact about the loop body `ExprLoop.etBody`: a `done` step returns its state
unchanged and never moves the cursor. Parsing only; no production change.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExprTailKind

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **The reported kind is preserved once the tail takes a step.** -/
theorem exprTail_kind_step {ts : Array LToken} {n p s i j : Nat} {lhs y : Instr Loc}
    {k₀ k' : Kind} (h : frun (exprTail ts (n + 1) p false s lhs k₀) i = .ok ((y, k'), j))
    (k : Kind) :
    frun (exprTail ts (n + 1) p false s lhs k) i = .ok ((y, k'), j) ∨
      (j = i ∧ y = lhs ∧ k' = k₀ ∧
        frun (exprTail ts (n + 1) p false s lhs k) i = .ok ((lhs, k), i)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExprTailKind.exprTail_kind_step h k

/-- The same, when the tail is known to take a step. -/
theorem exprTail_kind_of_ne {ts : Array LToken} {n p s i j : Nat} {lhs y : Instr Loc}
    {k₀ k' : Kind} (h : frun (exprTail ts (n + 1) p false s lhs k₀) i = .ok ((y, k'), j))
    (hj : j ≠ i) (k : Kind) :
    frun (exprTail ts (n + 1) p false s lhs k) i = .ok ((y, k'), j) := by
  rcases exprTail_kind_step h k with h' | ⟨rfl, -⟩
  · exact h'
  · exact absurd rfl hj

section AnyKind

open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ExprLoop

variable {α : Type}

/-- **The operator loop, with operands at any reported kind.** -/
theorem frun_exprTail_items_any {ts : Array LToken} (K : Nat → α → List Token)
    (W : α → Instr Loc) (hK2 : ∀ b, K 2 b = K 0 b)
    (hArg : ∀ {m i : Nat} {b : α} {rest : List Token} {x : Instr Loc} {k : Kind},
      (KL ts).drop i = K 0 b ++ .rparen :: rest →
      frun (expr ts m 0 false) i = .ok ((x, k), i + (K 0 b).length) →
      frun (argList ts (m + 1)) i = .ok ([x], i + (K 0 b).length + 1))
    (G : α → Prop) (N : Nat)
    (IH : ∀ b, G b → ∀ c p' v rest i, p' ≤ 13 → (KL ts).drop i = K p' b ++ v :: rest →
      Stops p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (K p' b).length) ∧
        relocInstr Loc.dummy x = W b)
    (p s : Nat) (lhs : Instr Loc) (k : Kind) (items : List (Item α)) (u : Token)
    (r : List Token) (i : Nat) (h : (KL ts).drop i = items.flatMap (Item.kinds K) ++ u :: r)
    (hc : ChainOk K p u items) (hu : Stops p u)
    (hG : ∀ it ∈ items, ∀ b ∈ it.trees, G b) (hk : k = .plain ∨ k = .call) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + (items.flatMap (Item.kinds K)).length) ∧
      relocInstr Loc.dummy x = items.foldl (Item.apply W) (relocInstr Loc.dummy lhs) ∧
      (k' = .plain ∨ k' = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExprTailKind.frun_exprTail_items_any K W hK2 hArg G N IH
    p s lhs k items u r i h hc hu hG hk

/-- **The operator loop, with operands and left operand at any kind.** -/
theorem frun_exprTail_items_anyk {ts : Array LToken} (K : Nat → α → List Token)
    (W : α → Instr Loc) (hK2 : ∀ b, K 2 b = K 0 b)
    (hArg : ∀ {m i : Nat} {b : α} {rest : List Token} {x : Instr Loc} {k : Kind},
      (KL ts).drop i = K 0 b ++ .rparen :: rest →
      frun (expr ts m 0 false) i = .ok ((x, k), i + (K 0 b).length) →
      frun (argList ts (m + 1)) i = .ok ([x], i + (K 0 b).length + 1))
    (G : α → Prop) (N : Nat)
    (IH : ∀ b, G b → ∀ c p' v rest i, p' ≤ 13 → (KL ts).drop i = K p' b ++ v :: rest →
      Stops p' v →
      ∃ x k, frun (expr ts (N + c) p' false) i = .ok ((x, k), i + (K p' b).length) ∧
        relocInstr Loc.dummy x = W b)
    (p s : Nat) (lhs : Instr Loc) (k : Kind) (items : List (Item α)) (u : Token)
    (r : List Token) (i : Nat) (h : (KL ts).drop i = items.flatMap (Item.kinds K) ++ u :: r)
    (hc : ChainOk K p u items) (hu : Stops p u)
    (hG : ∀ it ∈ items, ∀ b ∈ it.trees, G b) :
    ∃ x k', frun (exprTail ts (N + 1 + 1) p false s lhs k) i =
        .ok ((x, k'), i + (items.flatMap (Item.kinds K)).length) ∧
      relocInstr Loc.dummy x = items.foldl (Item.apply W) (relocInstr Loc.dummy lhs) ∧
      (k' = .plain ∨ k' = .call ∨ k' = k) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ExprTailKind.frun_exprTail_items_anyk K W hK2 hArg G N IH
    p s lhs k items u r i h hc hu hG

end AnyKind

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExprTailKind
