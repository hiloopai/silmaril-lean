module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FoldedCursor.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFoldedCursor

/-! # The production folded cursor on trees of one-instruction operations

This is the first, profile-independent step of folded-WAT read-back. It changes no production
code and claims nothing about arbitrary folded WAT, nor about validation.

**Accepted syntax.** A folded tree `FTree` is spelled `(name imm… operand…)`. The operands are
again folded trees. Each node must satisfy the cursor hypothesis `FTree.Reads I`:
* **Head.** `name` is not one of `block`, `loop`, `try_table`, `if`.
* **Token boundary.** Production `Source.plain? I` on `name imm… operand…` returns exactly the
  node's instruction. Its unconsumed rest is exactly the operands' S-expressions.

**The cursor** follows production `Source.foldedFuel?` and `Source.exprFuel?`:
* `foldedFuel_ftree`: at fuel `t.need` or more, `foldedFuel?` on `t.sexp` returns the postorder
  code `t.code`. That is the operands' code from left to right, then the node's instruction.
* `exprFuel_ftrees`: a sequence of folded trees reads as the concatenation of their codes.
* `expr_ftrees`: the same at `Source.expr?`'s own budget, `1 + Σ (syntaxNodes x + 1)`. That
  budget is at least `FTree.needs`, so no fuel hypothesis remains.

**Fixtures** (`expr_foldedNested`, `expr_foldedCall`). Both are kernel-checked through the
generic lemma, in the context with locals `$x_0`, `$x_1` and functions `$f_0`, `$f_1`:
* `(i32.add (local.get $x_0) (i32.mul (i32.const 7) (local.get $x_1)))`;
* `(i32.sub (call $f_1 (local.get $x_0) (i32.const -3)) (local.get $x_1))`.

Each reads as its exact postorder code.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- **One folded tree**: production `foldedFuel?` returns its postorder code. -/
theorem foldedFuel_ftree (I : IdCtx) (t : FTree) (h : t.Reads I) (f : Nat) (hf : t.need ≤ f) :
    (Source.foldedFuel? f I t.sexp).map Subtype.val = some t.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FoldedCursor.folded_node I t h f hf

/-- **A sequence of folded trees**: production `exprFuel?` returns their codes in order. -/
theorem exprFuel_ftrees (I : IdCtx) (ts : List FTree) (h : FTree.ReadsAll I ts) (f : Nat)
    (hf : FTree.needs ts ≤ f) :
    (Source.exprFuel? f I (FTree.sexps ts)).map Subtype.val = some (FTree.codes ts) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FoldedCursor.folded_seq I ts h f hf

/-- **At `Source.expr?`'s own budget**: no fuel hypothesis. -/
theorem expr_ftrees (I : IdCtx) (ts : List FTree) (h : FTree.ReadsAll I ts) :
    (Source.expr? I (FTree.sexps ts)).map Subtype.val = some (FTree.codes ts) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FoldedCursor.expr_sexps I ts h

/-- The nested fixture reads as its postorder code. -/
theorem expr_foldedNested :
    (Source.expr? foldedCtx [foldedNested.sexp]).map Subtype.val =
      some [.localGet ⟨⟨0, by decide⟩⟩, .intConst .i32 7, .localGet ⟨⟨1, by decide⟩⟩,
        .intBinOp .i32 .mul, .intBinOp .i32 .add] :=
  expr_ftrees foldedCtx [foldedNested]
    Proofs.Wasm.Wax.Full.Decompile.Param.FoldedCursor.nested_reads

/-- The call fixture reads as its postorder code, the call resolved by name. -/
theorem expr_foldedCall :
    (Source.expr? foldedCtx [foldedCall.sexp]).map Subtype.val =
      some [.localGet ⟨⟨0, by decide⟩⟩, .intConst .i32 (-3), .call ⟨⟨1, by decide⟩⟩,
        .localGet ⟨⟨1, by decide⟩⟩, .intBinOp .i32 .sub] :=
  expr_ftrees foldedCtx [foldedCall]
    Proofs.Wasm.Wax.Full.Decompile.Param.FoldedCursor.call_reads

end Silmaril.Wasm.Wax.Full.Decompile.Param
