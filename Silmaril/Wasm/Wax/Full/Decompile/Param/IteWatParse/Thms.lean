module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteWatParse

/-! # The WAT reader on a flat result-valued `if`

Wax's `.plain` printer emits a result-valued `if` as a flat run: `if (result T)`, the then-branch,
`else` and the else-branch when that branch is not empty, then `end`. The condition is whatever
precedes the `if` in the instruction sequence. This is the reader half of that seam, the `if`
counterpart of `BlockWatParse` (#9448). It makes no printer, layout or elaboration claim.

**Premises, all explicit.**
* **Splitter and balance.** Each branch is `Balanced`: non-control tokens and nested
  `block`/`loop … end` groups. A `Balanced` run contains no `else` at any depth, so the
  then-branch has no top-level `else`. Production `Source.splitControl true 0` cuts the
  then-branch at the first top-level `else`, so this premise cannot be dropped. The then-branch
  starts with an atom when it is not empty, as the header parse needs.
* **The label context.** Each branch is read by `Source.exprFuel?` in the context with one
  **unnamed** label pushed. The locals are unchanged.
* **Suffix ambiguity.** An unnamed `if`'s `else` and `end` each try to claim a following `$id`
  as their label. So `rest` must not start with an `$id`, and with `else` neither may the
  else-branch.
* **Fuel.** Both branches are read at fuel `f`. The step runs at `f + 1` in `controlFuel?` and at
  `f + 2` in `exprFuel?`, which hands `f + 1` to the rest.

**Results.**
* `controlFuel_ifElse`, `exprFuel_ifElse`: `if (result T) a else b end rest` reads as
  `.if_ (.value T) ca cb`, then `rest`.
* `controlFuel_ifNoElse`, `exprFuel_ifNoElse`: `if (result T) a end rest` reads as
  `.if_ (.value T) ca []`. Production reads this form; a result-valued `if` with no `else` does
  not validate, and no validation is claimed here.
* `expr_ite_rep`, `expr_iteNoElse_rep`: kernel-checked representatives on production
  `Source.expr?`. The first has a nested `block` in its then-branch.

Not claimed: named labels, typed `if` parameters, non-integer results, `if` nested inside a
branch, the printer side, or multi-function composition.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding

/-- **Explicit `else`, control step.** -/
theorem controlFuel_ifElse (I : IdCtx) (t : IntType) {a b : List SExp} (ca cb : List Wasm.Instr)
    (rest : List SExp) (f : Nat) (ha : Balanced a) (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y)
    (hb : Balanced b) (hb0 : ∀ n, b.head? ≠ some (.atom (.id n)))
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca)
    (hcb : (Source.exprFuel? f { I with labels := none :: I.labels } b).map Subtype.val =
      some cb) :
    ((Source.controlFuel? (f + 1) I
      (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (a ++ .atom (.sym "else") :: (b ++ .atom (.sym "end") :: rest)))).map
      fun p => (p.instruction, p.rest)) = some (.if_ (.value (.num (.int t))) ca cb, rest) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatParse.control_ifElse I t ca cb rest f ha ha0 hb hb0
    hrest hca hcb

/-- **Omitted `else`, control step.** -/
theorem controlFuel_ifNoElse (I : IdCtx) (t : IntType) {a : List SExp} (ca : List Wasm.Instr)
    (rest : List SExp) (f : Nat) (ha : Balanced a) (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca) :
    ((Source.controlFuel? (f + 1) I
      (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (a ++ .atom (.sym "end") :: rest))).map
      fun p => (p.instruction, p.rest)) = some (.if_ (.value (.num (.int t))) ca [], rest) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatParse.control_ifNoElse I t ca rest f ha ha0 hrest hca

/-- **Explicit `else`, cursor step.** -/
theorem exprFuel_ifElse (I : IdCtx) (t : IntType) {a b : List SExp} (ca cb : List Wasm.Instr)
    (rest : List SExp) (f : Nat) (ha : Balanced a) (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y)
    (hb : Balanced b) (hb0 : ∀ n, b.head? ≠ some (.atom (.id n)))
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca)
    (hcb : (Source.exprFuel? f { I with labels := none :: I.labels } b).map Subtype.val =
      some cb) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (a ++ .atom (.sym "else") :: (b ++ [.atom (.sym "end")])) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun d => .if_ (.value (.num (.int t))) ca cb :: d.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatParse.exprFuel_ifElse I t ca cb rest f ha ha0 hb hb0
    hrest hca hcb

/-- **Omitted `else`, cursor step.** -/
theorem exprFuel_ifNoElse (I : IdCtx) (t : IntType) {a : List SExp} (ca : List Wasm.Instr)
    (rest : List SExp) (f : Nat) (ha : Balanced a) (ha0 : ∀ x ∈ a.head?, ∃ y, x = .atom y)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } a).map Subtype.val =
      some ca) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (a ++ [.atom (.sym "end")]) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun d => .if_ (.value (.num (.int t))) ca [] :: d.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatParse.exprFuel_ifNoElse I t ca rest f ha ha0 hrest hca

/-! ## Checked representatives -/

/-- The context naming the parameters `x_0`, `x_1`. -/
def iteRepCtx : IdCtx := { locals := [some "x_0", some "x_1"] }

/-- `local.get $x_0 if (result i32) block (result i32) local.get $x_1 end else local.get $x_0
end`: the body Wax prints for `if x_0 => i32 { do i32 { x_1 } } else { x_0 }`. -/
def iteRepToks : List SExp :=
  [.atom (.sym "local.get"), .atom (.id "x_0"),
   .atom (.sym "if"), listOf [.atom (.sym "result"), .atom (.sym "i32")],
   .atom (.sym "block"), listOf [.atom (.sym "result"), .atom (.sym "i32")],
   .atom (.sym "local.get"), .atom (.id "x_1"), .atom (.sym "end"),
   .atom (.sym "else"), .atom (.sym "local.get"), .atom (.id "x_0"), .atom (.sym "end")]

/-- Its Core code. -/
def iteRepCode : List Wasm.Instr :=
  [.localGet ⟨0⟩, .if_ (.value (.num (.int .i32)))
    [.block (.value (.num (.int .i32))) [.localGet ⟨1⟩]] [.localGet ⟨0⟩]]

/-- **Explicit `else`, with a nested block**, checked by the kernel on production `Source.expr?`. -/
theorem expr_ite_rep : (Source.expr? iteRepCtx iteRepToks).map Subtype.val = some iteRepCode := by
  rfl

/-- `local.get $x_0 if (result i32) local.get $x_1 end`. -/
def iteNoElseRepToks : List SExp :=
  [.atom (.sym "local.get"), .atom (.id "x_0"),
   .atom (.sym "if"), listOf [.atom (.sym "result"), .atom (.sym "i32")],
   .atom (.sym "local.get"), .atom (.id "x_1"), .atom (.sym "end")]

/-- **Omitted `else`**, checked by the kernel on production `Source.expr?`. -/
theorem expr_iteNoElse_rep :
    (Source.expr? iteRepCtx iteNoElseRepToks).map Subtype.val =
      some [.localGet ⟨0⟩, .if_ (.value (.num (.int .i32))) [.localGet ⟨1⟩] []] := by
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
