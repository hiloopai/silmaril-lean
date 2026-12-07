module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockWatParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBlockWatParse

/-! # The WAT reader on a flat typed value block

Wax's `.plain` printer emits a value-typed block as a flat run:
`block (result T)`, then the body's lines one level in, then `end`. This is the reader half of
that block's WAT seam. It makes no printer, layout or elaboration claim.

* **The body split** (`splitControl_body_end`). Production `Source.splitControl`, scanning from
  depth `0`, passes over a `Balanced` body whole and stops at the `end` after it. A balanced
  body may hold nested `block`/`loop … end` groups.
* **The control step** (`controlFuel_block`). Production `Source.controlFuel?` reads
  `block (result T) body end rest` as `.block (.value T) code`, leaving `rest`, for an integer
  type `T`. The premises:
  * `body` is balanced, and starts with an atom when it is not empty;
  * `rest` does not start with an `$id` atom, which an unnamed block's `end` would claim;
  * `Source.exprFuel?` reads `body` as `code` in the context with one unnamed label pushed.
    The locals are unchanged, so named `local.get`/`local.set` resolve as outside the block.
* **The cursor step** (`exprFuel_block`). The same as one step of `Source.exprFuel?`: the block,
  then its read of `rest`. It composes with any body cursor.
* **A checked representative** (`expr_nested_rep`). Two nested value blocks over three named
  locals read back exactly, checked by the kernel on production `Source.expr?`.

Not claimed: `loop`/`if`, named labels, typed `select`, validation, or the printer side.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding

/-- **The body split**: the scan passes over a balanced body and stops at the next `end`. -/
theorem splitControl_body_end (s : Bool) {body : List SExp} (hb : Balanced body)
    (rest : List SExp) :
    Source.splitControl s 0 (body ++ .atom (.sym "end") :: rest) =
      (body, .atom (.sym "end") :: rest) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockWatParse.split_body_end s hb rest

/-- **The control step** on `block (result T) body end rest`. -/
theorem controlFuel_block (I : IdCtx) (t : IntType) {body : List SExp} (code : List Wasm.Instr)
    (rest : List SExp) (f : Nat) (hb : Balanced body) (hb0 : ∀ x ∈ body.head?, ∃ a, x = .atom a)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hbody : (Source.exprFuel? f { I with labels := none :: I.labels } body).map Subtype.val =
      some code) :
    ((Source.controlFuel? (f + 1) I
      (.atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (body ++ .atom (.sym "end") :: rest))).map fun p => (p.instruction, p.rest)) =
      some (.block (.value (.num (.int t))) code, rest) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockWatParse.control_block I t code rest f hb hb0 hrest
    hbody

/-- **The cursor step**: one value block, then the rest. -/
theorem exprFuel_block (I : IdCtx) (t : IntType) {body : List SExp} (code : List Wasm.Instr)
    (rest : List SExp) (f : Nat) (hb : Balanced body) (hb0 : ∀ x ∈ body.head?, ∃ a, x = .atom a)
    (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hbody : (Source.exprFuel? f { I with labels := none :: I.labels } body).map Subtype.val =
      some code) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "block") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (body ++ [.atom (.sym "end")]) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun d => .block (.value (.num (.int t))) code :: d.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BlockWatParse.exprFuel_block I t code rest f hb hb0 hrest
    hbody

/-! ## A checked representative -/

/-- The context naming the locals `x_0`, `x_1`, `x_2`. -/
def repCtx : IdCtx := { locals := [some "x_0", some "x_1", some "x_2"] }

/-- `block (result i32) local.get $x_0 block (result i32) local.get $x_1 local.get $x_2 i32.add
end i32.mul end`. -/
def repToks : List SExp :=
  [.atom (.sym "block"), listOf [.atom (.sym "result"), .atom (.sym "i32")],
   .atom (.sym "local.get"), .atom (.id "x_0"),
   .atom (.sym "block"), listOf [.atom (.sym "result"), .atom (.sym "i32")],
   .atom (.sym "local.get"), .atom (.id "x_1"), .atom (.sym "local.get"), .atom (.id "x_2"),
   .atom (.sym "i32.add"), .atom (.sym "end"), .atom (.sym "i32.mul"), .atom (.sym "end")]

/-- The Core code it reads as. -/
def repCode : List Wasm.Instr :=
  [.block (.value (.num (.int .i32))) [.localGet ⟨0⟩,
    .block (.value (.num (.int .i32))) [.localGet ⟨1⟩, .localGet ⟨2⟩, .intBinOp .i32 .add],
    .intBinOp .i32 .mul]]

/-- **The representative**, checked by the kernel on production `Source.expr?`. -/
theorem expr_nested_rep : (Source.expr? repCtx repToks).map Subtype.val = some repCode := by
  rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
