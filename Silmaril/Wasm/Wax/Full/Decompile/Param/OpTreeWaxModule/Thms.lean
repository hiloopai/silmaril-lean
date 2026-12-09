module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Thms
public import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxModule

/-! # Source-WAT module read-back of Wax's rendering of every lowered operator tree

Composes the `module?` steps of `OpTreeWaxContext` with the lexer (`OpTreeWaxLex`) and the exact
rendering (`OpTreeWaxText`). No premise on any identifier context remains.

## Unconditional: the parse of Wax's tree

* **The module** (`module_waxTree`): the production `Source.module?` reads the identifier-form
  document `waxTree t e` as exactly `treeMod t (e.code t)`, for every integer type `t` and tree
  `e`. Both `field?` passes run in the context `module?` derives itself, which is `passCtx t`
  (`provisional_eq`, `refined_eq`). Its fixed-point, `IdCtx.Ok`, import-order and start checks
  pass.
* **The canonical parser** (`parseCanonical_waxTree`) rejects `waxTree t e` under every policy:
  it needs exactly one top-level `(module …)`, and `waxTree t e` is two bare fields.
* **The supported parser** (`parseSupported_waxTree`): `parseSupported?` therefore falls back
  to `Source.module?` and reads `waxTree t e` as `treeMod t (e.code t)`.

## Unconditional: Wax's rendering reads back

* **Text read-back** (`textCore_waxText`, `renderModule_treeLowered_readback`): the production
  lexer followed by `parseSupported?` (`CoreWat.textCore`) reads Wax's rendering
  `Wat.renderModule .plain (treeLowered t e)` back as `treeMod t (e.code t)`. There are no
  hypotheses: this leg starts from the lowered module `treeLowered t e` and uses neither
  `compileWat` nor `Task.lowerTree`.

## Under exactly `Task.lowerTree t e`: the `compileWat` round trip

* **The decompiler round trip** (`compileWat_readback_of_lowerTree`): `compileWat {} .plain` on
  the source `Render.render (treeAst t e)` returns `waxText t e`, which `textCore` reads back as
  `treeMod t (e.code t)`. `Task.lowerTree t e` is the only premise, and only this leg uses it.
  The input `Render.render (treeAst t e)` is related to the production decompiler by the
  existing theorem `decompile_treeMod` (`Convert.decompile (treeMod t (e.code t)) =
  .ok (treeAst t e)`); the decompiler itself is not invoked here.

Wax's text is identifier form, read by the source elaborator `Source.module?`. It is not
canonical Core WAT, and nothing here relates it to the canonical renderer's text. This is text
read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding.Wat

/-- **The module**: `Source.module?` reads `waxTree t e` as exactly `treeMod t (e.code t)`. -/
theorem module_waxTree (t : IntType) (e : OpTree) :
    (Source.module? (waxTree t e)).map Subtype.val = some (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxModule.module_wax t e

/-- The canonical parser rejects `waxTree t e`, under every policy. -/
theorem parseCanonical_waxTree (p : CanonicalPolicy) (t : IntType) (e : OpTree) :
    parseCanonicalWith? p (waxTree t e) = none :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxModule.parseCanonical_none p t e

/-- **The supported parser** reads `waxTree t e` as exactly `treeMod t (e.code t)`. -/
theorem parseSupported_waxTree (t : IntType) (e : OpTree) :
    parseSupported? (waxTree t e) = some (treeMod t (e.code t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxModule.parseSupported_waxTree t e

/-- **Text read-back**: the production lexer and `parseSupported?` read `waxText t e` back as
`treeMod t (e.code t)`. -/
theorem textCore_waxText (t : IntType) (e : OpTree) :
    CoreWat.textCore (waxText t e) = some (treeMod t (e.code t)) := by
  rw [CoreWat.textCore, sexpWatFullExec_waxText, Option.bind_some, parseSupported_waxTree]

/-- **Wax's rendering of every lowered operator tree reads back as `treeMod t (e.code t)`.** -/
theorem renderModule_treeLowered_readback (t : IntType) (e : OpTree) :
    ∃ txt, Wat.renderModule .plain (treeLowered t e) = .ok txt ∧
      CoreWat.textCore txt = some (treeMod t (e.code t)) :=
  ⟨_, renderModule_treeLowered_eq t e, textCore_waxText t e⟩

/-- **The decompiler round trip**, under exactly `Task.lowerTree t e`: `compileWat` on
`Render.render (treeAst t e)` returns a text that reads back as `treeMod t (e.code t)`. The
input is related to the production decompiler by `decompile_treeMod`, which is not invoked
here. -/
theorem compileWat_readback_of_lowerTree (t : IntType) (e : OpTree) (hL : Task.lowerTree t e) :
    ∃ s, Render.render (treeAst t e) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (waxText t e) ∧
      CoreWat.textCore (waxText t e) = some (treeMod t (e.code t)) := by
  obtain ⟨s, hr, hc⟩ := compileWat_eq_waxText_of_lowerTree t e hL
  exact ⟨s, hr, hc, textCore_waxText t e⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
