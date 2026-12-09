module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc

/-! # The source-WAT function field of Wax's rendering of an operator tree

* **Lexed body = cursor tokens** (`waxBody_eq_srcToks`): the body atoms the production lexer
  reads from Wax's rendering (`waxBody`) are exactly the tokens the expression cursor
  reads (`OpTree.srcToks`). For each operator, Wax's printed mnemonic is the canonical keyword.
* **Header** (`header_func`): `Source.header? "func"` splits the function field into
  `funcHeader t (e.srcToks t)`.
* **Local context** (`funcLocals_waxField`): the production `header?`, `typeUse?` and `local?`
  compute the locals that `func?` adds to the context as exactly `[some "x_0", some "x_1"]`. The
  names come from the parameters `(param $x_0 T) (param $x_1 T)`; there are no declared locals.
* **Function field** (`func_waxField`): `Source.WithUses.func?` reads the function field of
  `waxTree t e` as the function with type `0`, no locals and body exactly `e.code t`, its export
  `"run"`, the function name `f_0`, and no implicit type uses.
* **Plain expression** (`expr_srcToks_plain`): the plain `Source.expr?` (no uses) also reads a
  tree's body tokens as exactly `e.code t`.
* **Production dispatch** (`field_waxField`): `Source.field?`, which `module?` applies to each
  field, reads the function field as the same result. It first tries `inlineImportField?`,
  which fails, and then the plain `Source.func?`, which succeeds before `WithUses.func?` is
  tried.

`func_waxField` and `field_waxField` hold in any identifier context `I` such that
* the first type name is `t_0` and type `0` is `[T T] → [T]`,
* there are no locals,
* `I` extended by the locals `x_0`, `x_1` is well formed (`IdCtx.Ok`).

These are hypotheses on `I`. This file does not show that `Source.module?` builds such a context
for `waxTree t e`, says nothing about its type field, and makes no statement about `module?` or
`parseSupported?`. Identifier-form text,
not canonical Core WAT; text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding

/-- The body atoms the lexer reads are the cursor's tokens. -/
theorem waxBody_eq_srcToks (t : IntType) (e : OpTree) : waxBody t e = e.srcToks t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.waxBody_eq_srcToks t e

/-- `Source.header? "func"` splits the function field into `funcHeader`. -/
theorem header_func (t : IntType) (e : OpTree) :
    Source.header? "func" (listOf (waxFuncHead t ++ e.srcToks t)) =
      some (funcHeader t (e.srcToks t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.header_func t e

/-- **The local context**: the locals the production `func?` adds, computed from the field's
type use and declared locals, are exactly `x_0`, `x_1`. -/
theorem funcLocals_waxField (I : IdCtx) (ts : List (Option String)) (t : IntType) (e : OpTree)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩) :
    (do
      let h ← Source.header? "func" (listOf (waxFuncHead t ++ waxBody t e))
      let tu ← Source.typeUse? I h
      let ls ← Source.concat? (Source.local? I) h.locals
      pure (tu.parameters ++ ls.1.map Prod.snd)) = some [some "x_0", some "x_1"] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.funcLocals_waxField I ts t e hT hF

/-- **The function field**: `func?` reads the function field of `waxTree t e`, in any context
whose type `$t_0` is `[T T] → [T]`, with no locals, and that stays well formed with `x_0`, `x_1`
as locals. -/
theorem func_waxField (I : IdCtx) (ts : List (Option String)) (t : IntType) (e : OpTree)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.WithUses.func? I (listOf (waxFuncHead t ++ waxBody t e))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], e.code t⟩ :: selfExports ["run"], { funcs := [some "f_0"] }, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.func_waxField I ts t e hT hF hL hOk

/-- The plain `Source.expr?` reads a tree's body tokens as exactly its code. -/
theorem expr_srcToks_plain (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (e : OpTree) : (Source.expr? I (e.srcToks t)).map Subtype.val = some (e.code t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.pexpr_srcToks I h t e

/-- **The production dispatch**: `Source.field?` reads the function field of `waxTree t e`, under
the same hypotheses on the context. -/
theorem field_waxField (I : IdCtx) (ts : List (Option String)) (t : IntType) (e : OpTree)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (listOf (waxFuncHead t ++ waxBody t e))).map Subtype.val =
      some (.func ⟨⟨0⟩, [], e.code t⟩ :: selfExports ["run"], { funcs := [some "f_0"] }, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc.field_waxField I ts t e hT hF hL hOk

end Silmaril.Wasm.Wax.Full.Decompile.Param
