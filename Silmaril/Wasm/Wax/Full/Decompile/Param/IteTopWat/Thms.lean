module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteTopWat

/-! # The explicit `if` model, printed by Wax's native printer and read back

`iteTopTcode t c a b` is an explicit one-function lowered body: a `BTree` condition `c`, then
one value `if` over the `BTree` branches `a` and `b` (`IteTopWat.Defs`). Production
`Wat.renderModule .plain` prints the single-function module around it, and production
`CoreWat.textCore` reads the text back as exactly `treeMod t (iteTopCode t c a b)`
(`textCore_renderModule_iteTop`). This holds for every such tree triple, rotations included, at
both integer types.

**The width bounds**, exact for this composition:
* `c.blockDepth ≤ 29`: the condition's lines sit at depth `1`, and the merged layout lemma needs
  `1 + c.blockDepth ≤ 30`;
* `a.blockDepth ≤ 28` and `b.blockDepth ≤ 28`: the branches sit one level in, at depth `2`;
* the `if` head at depth `1` fits unconditionally (`2 + 15 ≤ 78`).

These are sufficient, not necessary (see `BTreeWat`).

**The pieces, each scoped to this model.**
* **Pre-layout** (`nestFixed_valIf`, `nestFixed_iteTop`). A value `if` over `NestFixed` branches
  is `NestFixed`, since every pre-layout pass recurses into both branches. So
  `renderModule_oneFunc_nest` lays the module out around the body.
* **Hints** (`syntaxTypeHints_iteTop`). The tokens give no signature hint in any context. An
  `if (result T)` header, like a `block` one, has no parameters and one result.
* **The body read** (`expr_iteTop`). In every context whose locals are `x_0`, `x_1`, production
  `Source.expr?` reads the tokens as `iteTopCode t c a b`. It uses `btcursor` for the condition
  and #9492's `exprFuel_ifElse` for the `if`, whose branches `btcursor` reads, each with one
  unnamed label pushed.
* Lexing and bracketing reuse #9461 and #9498. The module step is #9474's
  `parseSupported_oneFuncWaxTree_of_hints`.

This is **read-back of an explicit target model**. It is not a `compileWat` result: no Wax source,
parsing or production lowering is involved, and nothing says production lowering reaches this
model. It is not a validation or semantic claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core

/-- **Pre-layout**: a value `if` over `NestFixed` branches is `NestFixed`. -/
theorem nestFixed_valIf (t : IntType) {th el : List Target.TInstr} (ha : NestFixed th)
    (hb : NestFixed el) : NestFixed [valIf t th el] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopWat.nestFixed_valIf t ha hb

theorem nestFixed_iteTop (t : IntType) (c a b : BTree) : NestFixed (iteTopTcode t c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopWat.nestFixed_iteTop t c a b

/-- **No signature hints** from the model's tokens. -/
theorem syntaxTypeHints_iteTop (t : IntType) (c a b : BTree) (R : IdCtx) :
    Source.syntaxTypeHints R (iteTopToks t c a b) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopWat.syntaxTypeHints_iteTop t c a b R

/-- **The body read** in every context naming the parameters. -/
theorem expr_iteTop (t : IntType) (c a b : BTree) (J : IdCtx)
    (h : J.locals = [some "x_0", some "x_1"]) :
    (Source.expr? J (iteTopToks t c a b)).map Subtype.val = some (iteTopCode t c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopWat.expr_iteTop t c a b J h

/-- **Wax's native rendering of the explicit `if` model reads back as its module.** -/
theorem textCore_renderModule_iteTop (t : IntType) (c a b : BTree) (hc : c.blockDepth ≤ 29)
    (ha : a.blockDepth ≤ 28) (hb : b.blockDepth ≤ 28) :
    ∃ txt, Wat.renderModule .plain (oneFuncLowered t (iteTopTcode t c a b)) = .ok txt ∧
      CoreWat.textCore txt = some (treeMod t (iteTopCode t c a b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteTopWat.textCore_renderModule_iteTop t c a b hc ha hb

end Silmaril.Wasm.Wax.Full.Decompile.Param
