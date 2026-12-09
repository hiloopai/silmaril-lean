module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeWaxField

/-! # Source-WAT module read-back of Wax's rendering of every lowered constant tree

The operator-tree read-back (#8794, #8811, #8806), extended to constant trees. It reuses the
certified function-field, context and bind steps with #8828's expression cursor, and needs no
lowering premise.

## The function field and `module?`'s contexts

* **The function field** (`cfield`): in any context whose first type name is `t_0`, whose type
  `0` is `[T T] → [T]`, with no locals, and that stays well formed with `x_0`, `x_1` as locals,
  `Source.field?` reads `(func $f_0 … <c.srcToks>)` as `cfuncDecls t c`, through the plain
  `Source.func?`.
* **In the module's own context** (`cfield_passCtx`): those premises hold for `passCtx t`.
* **`module?`'s steps** (`cprovisional_eq`, `cfields_passCtx`, `crefined_eq`): the provisional
  context `module?` assembles from the field hints is `passCtx t`. Both passes give
  `cpassOuts t c`. The refined context is `passCtx t` again.

## The parse of the one-function template, for any body behind an interface

`oneFuncWaxTree t xs` is one **fixed** bracketed identifier-form template, not arbitrary
single-function WAT. It consists of the common header and body tokens `xs`. The header has the
type `t_0`, and the function `f_0` with parameters `x_0`, `x_1`, exported as `run`.
`ctreeWaxTree t c` is `oneFuncWaxTree t c.srcToks`.

* **The module** (`module_oneFuncWaxTree`): `Source.module?` reads it as `treeMod t cd`. The body
  enters only through three explicit premises:
  * `hh`: it starts with an atom;
  * `hq`: every token is a plain symbol other than the six block and indirect-call keywords, or
    an identifier, so it contributes no signature hint;
  * `hx`: the production cursor `Source.expr?` reads it as `cd` in the parameters' context.
* **The supported parser** (`parseCanonical_oneFuncWaxTree`, `parseSupported_oneFuncWaxTree`): the
  canonical parser rejects the template under every policy, and `parseSupported?` reads it as
  `treeMod t cd`.

## Unconditional: the parse of Wax's tree

* **The module** (`module_ctreeWaxTree`): `Source.module?` reads `ctreeWaxTree t c` as exactly
  `treeMod t c.code`.
* **The supported parser** (`parseSupported_ctreeWaxTree`): the canonical parser rejects the two
  bare fields under every policy (`parseCanonical_ctreeWaxTree`), so `parseSupported?` reads the
  tree as `treeMod t c.code`.

## Unconditional: Wax's rendering reads back

* **Text read-back** (`textCore_ctreeWaxText`, `renderModule_ctreeLowered_readback`): the
  production lexer followed by `parseSupported?` (`CoreWat.textCore`) reads Wax's rendering
  `Wat.renderModule .plain (ctreeLowered t c)` back as `treeMod t c.code`, for every integer type
  and constant tree. There are no hypotheses.

`ctreeLowered t c` is the independently specified lowering **model**. Nothing here is about
production Wax lowering or `compileWat`. Identifier-form text read by the source elaborator, not
canonical Core WAT; text read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- **The function field** of a constant tree, under explicit premises on the context. -/
theorem cfield (I : IdCtx) (ts : List (Option String)) (t : IntType) (c : CTree t)
    (hT : I.types = some "t_0" :: ts)
    (hF : functionType? I ⟨0⟩ = some ⟨[.num (.int t), .num (.int t)], [.num (.int t)]⟩)
    (hL : I.locals = []) (hOk : (I ++ { locals := [some "x_0", some "x_1"] }).Ok) :
    (Source.field? I (listOf (waxFuncHead t ++ c.srcToks))).map Subtype.val =
      some (cfuncDecls t c, { funcs := [some "f_0"] }, []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.cfield I ts t c hT hF hL hOk

/-- The function field in the context `module?` builds. -/
theorem cfield_passCtx (t : IntType) (c : CTree t) :
    (Source.field? (passCtx t) (listOf (waxFuncHead t ++ c.srcToks))).map Subtype.val =
      some (cfuncDecls t c, { funcs := [some "f_0"] }, []) :=
  cfield (passCtx t) [] t c rfl rfl rfl
    (Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.passCtx_locals_ok t)

/-- The provisional context `module?` assembles from the field hints is `passCtx t`. -/
theorem cprovisional_eq (t : IntType) (c : CTree t) :
    IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (ctreeFields t c).flatMap Source.rawTypeNames }) (ctreeFields t c)).map
          Prod.fst) ++
      implicitCtx (implicitTypes (IdCtx.concat ((List.map (Source.fieldHintAt
        { types := (ctreeFields t c).flatMap Source.rawTypeNames }) (ctreeFields t c)).map
          Prod.fst)).typedefs
        ((List.map (Source.fieldHintAt
          { types := (ctreeFields t c).flatMap Source.rawTypeNames }) (ctreeFields t c)).flatMap
            Prod.snd)) = passCtx t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.cprovisional_eq t c

/-- Both passes in `passCtx t` give `cpassOuts t c`. -/
theorem cfields_passCtx (t : IntType) (c : CTree t) :
    (Source.mapCertified (Source.field? (passCtx t)) (ctreeFields t c)).map Subtype.val =
      some (cpassOuts t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.cfields_val _ t c rfl

/-- The refined context assembled from the outputs is `passCtx t` again. -/
theorem crefined_eq (t : IntType) (c : CTree t) :
    IdCtx.concat ((cpassOuts t c).map (·.2.1)) ++
      implicitCtx (implicitTypes (IdCtx.concat ((cpassOuts t c).map (·.2.1))).typedefs
        ((cpassOuts t c).flatMap (·.2.2))) = passCtx t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.crefined_eq t c

/-- **The module, behind the body interface**: `Source.module?` reads the fixed identifier-header
template `oneFuncWaxTree t xs` as `treeMod t cd`, when the body starts with an atom (`hh`), has no
signature-hint tokens (`hq`), and is read as `cd` by the production cursor in the parameters'
context (`hx`). This is only about this template, not about arbitrary single-function WAT. -/
theorem module_oneFuncWaxTree (t : IntType) (xs : List SExp) (cd : List Silmaril.Wasm.Instr)
    (hh : ∃ a r, xs = .atom a :: r)
    (hq : ∀ x ∈ xs, (∃ s, x = .atom (.sym s) ∧ s ≠ "call_indirect" ∧ s ≠ "return_call_indirect" ∧
      s ≠ "block" ∧ s ≠ "loop" ∧ s ≠ "if" ∧ s ≠ "try_table") ∨ ∃ n, x = .atom (.id n))
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd) :
    (Source.module? (oneFuncWaxTree t xs)).map Subtype.val = some (treeMod t cd) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.module_gen t xs cd hh hq hx

/-- The canonical parser rejects the fixed identifier-header template `oneFuncWaxTree t xs`, for
any body tokens `xs`, under every policy. -/
theorem parseCanonical_oneFuncWaxTree (p : CanonicalPolicy) (t : IntType) (xs : List SExp) :
    parseCanonicalWith? p (oneFuncWaxTree t xs) = none :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.parseCanonical_gen p t xs

/-- **The supported parser** reads the fixed identifier-header template `oneFuncWaxTree t xs` as
`treeMod t cd`, behind the same body interface. -/
theorem parseSupported_oneFuncWaxTree (t : IntType) (xs : List SExp) (cd : List Silmaril.Wasm.Instr)
    (hh : ∃ a r, xs = .atom a :: r)
    (hq : ∀ x ∈ xs, (∃ s, x = .atom (.sym s) ∧ s ≠ "call_indirect" ∧ s ≠ "return_call_indirect" ∧
      s ≠ "block" ∧ s ≠ "loop" ∧ s ≠ "if" ∧ s ≠ "try_table") ∨ ∃ n, x = .atom (.id n))
    (hx : ∀ J : IdCtx, J.locals = [some "x_0", some "x_1"] →
      (Source.expr? J xs).map Subtype.val = some cd) :
    parseSupported? (oneFuncWaxTree t xs) = some (treeMod t cd) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.parseSupported_gen t xs cd hh hq hx

/-- **The module**: `Source.module?` reads `ctreeWaxTree t c` as exactly `treeMod t c.code`. -/
theorem module_ctreeWaxTree (t : IntType) (c : CTree t) :
    (Source.module? (ctreeWaxTree t c)).map Subtype.val = some (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.cmodule t c

/-- The canonical parser rejects `ctreeWaxTree t c`, under every policy. -/
theorem parseCanonical_ctreeWaxTree (p : CanonicalPolicy) (t : IntType) (c : CTree t) :
    parseCanonicalWith? p (ctreeWaxTree t c) = none :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.cparseCanonical p t c

/-- **The supported parser** reads `ctreeWaxTree t c` as exactly `treeMod t c.code`. -/
theorem parseSupported_ctreeWaxTree (t : IntType) (c : CTree t) :
    parseSupported? (ctreeWaxTree t c) = some (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxField.cparseSupported t c

/-- **Text read-back**: the production lexer and `parseSupported?` read `ctreeWaxText t c` back
as `treeMod t c.code`. -/
theorem textCore_ctreeWaxText (t : IntType) (c : CTree t) :
    CoreWat.textCore (ctreeWaxText t c) = some (treeMod t c.code) := by
  rw [CoreWat.textCore, sexpWatFullExec_ctreeWaxText, Option.bind_some,
    parseSupported_ctreeWaxTree]

/-- **Wax's rendering of every lowered constant tree reads back as `treeMod t c.code`.** -/
theorem renderModule_ctreeLowered_readback (t : IntType) (c : CTree t) :
    ∃ txt, Wat.renderModule .plain (ctreeLowered t c) = .ok txt ∧
      CoreWat.textCore txt = some (treeMod t c.code) :=
  ⟨_, renderModule_ctreeLowered_eq t c, textCore_ctreeWaxText t c⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
