module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModule.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestPreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestWatModule

/-! # A nested body's single-function module, lexed, bracketed and read back

This composes the nested-body steps (#9448, #9457, #9461, #9465) with the existing header,
field and `module?` steps (`OneFuncLex`, `CTreeWaxField`). The setting is the fixed
single-function template `oneFuncLowered t body`. It has one type `$t_0 = (t, t) → t` and one
function `$f_0` with parameters `$x_0`, `$x_1`, exported as `run`, no locals. The body is a
`NestList` at depth `1`.

* **Lexing and bracketing** (`sexpWatFullExec_oneFuncText_nest`). The production reader
  `sexpWatFullExec? .core3` reads the module text around the rendered body `s` as
  `oneFuncWaxTree t ts`.
* **No signature hints** (`syntaxTypeHints_nest`). If no token is `call_indirect` or
  `return_call_indirect` (`NoIndirect`), the body contributes no signature hint, in any
  context. An unlabelled block with one result and no parameters needs none.
* **The reader, with the hint fact as premise** (`module_oneFuncWaxTree_of_hints`,
  `parseSupported_oneFuncWaxTree_of_hints`). These restate `CTreeWaxField`'s
  `module_oneFuncWaxTree` / `parseSupported_oneFuncWaxTree`. The premise "every token is quiet"
  is replaced by the fact it was used for, `∀ R, Source.syntaxTypeHints R xs = []`. Quietness
  rules out `block` and the `(result T)` list.
* **Composition** (`parseSupported_nest`, `textCore_renderModule_nest`). The premises are:
  * the body is `NestFixed`, a `NestList` at depth `1`, and non-empty;
  * its tokens are `NoIndirect`;
  * production `Source.expr?` reads them as `cd` in every context whose locals are `x_0`, `x_1`
    (`hx`).

  Then Wax's native rendering of `oneFuncLowered t body` reads back through
  `CoreWat.textCore` as `treeMod t cd`.

`hx` stays a premise. Discharging it for a family, for example with #9448's
`exprFuel_nestBlock` and a body cursor, is separate. This is not a claim about production
lowering or `compileWat`, arbitrary WAT, bytes, validation or semantics.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core

/-- **Lexing and bracketing** the module text around a nested body. -/
theorem sexpWatFullExec_oneFuncText_nest (t : IntType) {words : Target.TInstr → List String}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words 1 is ls ts) {s : String} (hs : Wat.renderInstrs is 1 = .ok s) :
    Silmaril.Formats.SExpEncoding.Wat.sexpWatFullExec? .core3 (oneFuncText t s) =
      some (oneFuncWaxTree t ts) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatModule.sexpWatFullExec_oneFuncText_nest t h hs

/-- **No signature hints** from a nested body's tokens. -/
theorem syntaxTypeHints_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) (hn : NoIndirect ts) (R : IdCtx) :
    Source.syntaxTypeHints R ts = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatModule.syntaxTypeHints_nest h hn R

/-- **`module?`** on the template, with the hint fact as the premise. -/
theorem module_oneFuncWaxTree_of_hints (t : IntType) (xs : List SExp) (cd : List Wasm.Instr)
    (hh : ∃ a r, xs = .atom a :: r) (hz : ∀ R, Source.syntaxTypeHints R xs = [])
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd) :
    (Source.module? (oneFuncWaxTree t xs)).map Subtype.val = some (treeMod t cd) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatModule.module_gen' t xs cd hh hz hx

/-- **`parseSupported?`** on the template, with the hint fact as the premise. -/
theorem parseSupported_oneFuncWaxTree_of_hints (t : IntType) (xs : List SExp) (cd : List Wasm.Instr)
    (hh : ∃ a r, xs = .atom a :: r) (hz : ∀ R, Source.syntaxTypeHints R xs = [])
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd) :
    parseSupported? (oneFuncWaxTree t xs) = some (treeMod t cd) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatModule.parseSupported_gen' t xs cd hh hz hx

/-- **`parseSupported?`** on a nested body's template. -/
theorem parseSupported_nest (t : IntType) {words : Target.TInstr → List String}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words 1 is ls ts) (hne : is ≠ []) (hn : NoIndirect ts) (cd : List Wasm.Instr)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J ts).map Subtype.val = some cd) :
    parseSupported? (oneFuncWaxTree t ts) = some (treeMod t cd) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatModule.parseSupported_nest t h hne hn cd hx

/-- **Read-back of the native rendering** of a nested body's module. -/
theorem textCore_renderModule_nest (t : IntType) {words : Target.TInstr → List String}
    {body : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (hf : NestFixed body) (h : NestList words 1 body ls ts) (hne : body ≠ [])
    (hn : NoIndirect ts) (cd : List Wasm.Instr)
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J ts).map Subtype.val = some cd)
    {txt : String} (hr : Wat.renderModule .plain (oneFuncLowered t body) = .ok txt) :
    CoreWat.textCore txt = some (treeMod t cd) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatModule.textCore_renderModule_nest t hf h hne hn cd
    hx hr

end Silmaril.Wasm.Wax.Full.Decompile.Param
