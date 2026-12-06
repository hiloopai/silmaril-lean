module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeSourceParse

/-! # The source-WAT expression cursor on operator-tree bodies

In any identifier context `I` whose locals are exactly the two named parameters
(`I.locals = [some "x_0", some "x_1"]`):

* **One instruction** (`plain_leaf`, `plain_op`): the production `Source.plain?` consumes
  exactly one instruction's tokens. `local.get $x_k` is `localGet k` and the operator keyword is
  `intBinOp t o`, with the remaining tokens untouched. These hold for every remainder. The
  operator facts cover both integer types and all 13 operators, with both signedness choices,
  and are kernel-checked on the production match.
* **The cursor** (`cursor`): `Source.WithUses.exprFuel?`, given fuel at least the token count,
  reads `e.srcToks t ++ rest` as exactly `e.code t` followed by what it reads from `rest` with
  the remaining fuel. Uses are unchanged.
* **The expression** (`expr_srcToks`): `Source.WithUses.expr? I (e.srcToks t)` reads exactly
  `e.code t`, with no uses.

This is the expression-level step of reading the body of Wax's rendering back. It says nothing
about `func?` or `module?`, and nothing about which context `module?` builds; those are separate
steps. Text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- `local.get $x_k` is read as `localGet k`, for every remainder. -/
theorem plain_leaf (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (k : Fin 2) (rest : List Text.SExp) :
    ((Source.plain? I ((OpTree.param k).srcToks t ++ rest)).map
      fun p => (p.instruction, p.rest)) = some (.localGet ⟨⟨k.val, by omega⟩⟩, rest) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.plain_leaf I h t k rest

/-- An operator keyword is read as its integer binary operator, for every remainder. -/
theorem plain_op (I : IdCtx) (t : IntType) (o : IntBinOp) (rest : List Text.SExp) :
    ((Source.plain? I (.atom (.sym (opKeyword t o)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.intBinOp t o, rest) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.plain_op I t o rest

/-- **The cursor**: a tree's body tokens are read as exactly its code, then the rest. -/
theorem cursor (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (e : OpTree) (f : Nat) (rest : List Text.SExp) (hf : (e.srcToks t).length ≤ f) :
    (Source.WithUses.exprFuel? f I (e.srcToks t ++ rest)).map (fun d => (d.value, d.uses)) =
      (Source.WithUses.exprFuel? (f - (e.code t).length) I rest).map
        fun d => (e.code t ++ d.value, d.uses) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.cursor I h t e f rest hf

/-- **The expression**: `expr?` reads a tree's body tokens as exactly its code, with no uses. -/
theorem expr_srcToks (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (e : OpTree) :
    (Source.WithUses.expr? I (e.srcToks t)).map (fun d => (d.value, d.uses)) =
      some (e.code t, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.expr_srcToks I h t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
