module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxContext.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxModule

/-! # `Source.module?` and `parseSupported?` on Wax's rendering of every lowered operator tree

Composes the steps of `OpTreeWaxContext`, with no remaining premise on any identifier context:
* **The module** (`module_waxTree`): the production `Source.module?` reads the identifier-form
  document `waxTree t e` as exactly `treeMod t (e.code t)`, for every integer type `t` and tree
  `e`. Both `field?` passes run in the context `module?` derives itself, which is `passCtx t`
  (`provisional_eq`, `refined_eq`). Its fixed-point, `IdCtx.Ok`, import-order and start checks
  pass.
* **The canonical parser** (`parseCanonical_waxTree`) rejects `waxTree t e` under every policy.
  It needs exactly one top-level `(module …)`, and `waxTree t e` is two bare fields.
* **The supported parser** (`parseSupported_waxTree`): `parseSupported?` therefore falls back to
  `Source.module?` and reads `waxTree t e` as `treeMod t (e.code t)`.

This is the parse of the tree that the production lexer reads from Wax's text (`OpTreeWaxLex`).
The text-level composition is not stated here. Identifier-form, not canonical Core WAT; text
read-back, not validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat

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

end Silmaril.Wasm.Wax.Full.Decompile.Param
