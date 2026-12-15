module

public import Silmaril.Wasm.Wax.Full.Quote.Ast
public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Wasm.Modules
public meta import Silmaril.Wasm.Binary.Quote.Defs
public meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
public meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs
public meta import Lean.Elab.Term

/-! # Full WAX source literals

`wax%` requires a concrete expected type. There is no default target. Use `wax%[ast]`
or `wax%[core]` when inference leaves metavariables. An explicit selector fixes the
result type. An incompatible concrete expectation is an error before parsing.

* `Full.Module Loc` is exactly `Full.parseString`'s unspecialized AST, including identifier
  and instruction spans, attributes, hints and literal spellings where the parser keeps them.
* `Wasm.Module` requires no open conditions. `Pipeline.toOutput {}` lowers, resolves and
  validates the target. There are no command-line defines or feature overrides. Source
  feature declarations apply. `Bridge.toCoreModule` projects the payload. Its layout,
  output encoding, debug names, hints and other side metadata are discarded. There is no
  binary emission or decoding, configuration enumeration or intrinsic typing witness.

Only a Lean string literal is accepted. Raw multiline strings keep indentation and newlines.
Lean highlights the literal. Inner spans index its decoded UTF-8 bytes, starting at zero with
an exclusive end. Parse errors also give a one-based line and character column in that text.
Successful terms contain constructors and packed literals. They do no parsing or lowering.
-/

public meta section

namespace Silmaril.Wasm.Wax.Full.Quote

open Lean Elab Term

private inductive Backend where
  | ast | core
  deriving BEq

private def backendFor (chosen : Option Backend) (expected : Option Lean.Expr) :
    TermElabM Backend := do
  if let some t := expected then
    let t ← instantiateMVars t
    unless t.hasMVar do
      let inferred ← Meta.withReducible do
        if ← Meta.isDefEq t (mkConst ``Wasm.Module) then return Backend.core
        if ← Meta.isDefEq t (mkApp (mkConst ``Full.Module) (mkConst ``Loc)) then return Backend.ast
        throwError "wax%: unsupported target {t}. Expected Full.Module Loc or Wasm.Module."
      if let some explicitTarget := chosen then
        unless explicitTarget == inferred do
          throwError "wax%: selector disagrees with the expected target."
      return inferred
  if let some explicitTarget := chosen then return explicitTarget
  throwError "wax%: target unknown. Use wax%[ast] or wax%[core]."

private def lowerCore (ast : Full.Module Loc) : TermElabM Lean.Expr := do
  unless (Pipeline.openConds ast).isEmpty do
    throwError "wax%: Core projection requires closed conditions. Specialize the AST first."
  let out ← match Pipeline.toOutput {} ast with
    | .ok out => pure out
    | .error (.typing m) => throwError "wax%: typing: {m}"
    | .error (.resolve m) => throwError "wax%: resolution: {m}"
    | .error e => throwError "wax%: {e.message}"
  match Bridge.toCoreModule out.payload with
  | .ok (core, _) => return Wasm.Binary.Quote.quoteModule core
  | .error (.feature name) => throwError "wax%: outside Core 3 projection: {name}"
  | .error e => throwError "wax%: Core 3 projection failed: {repr e}"

/-- Quote a full WAX literal. Use a concrete expected type or an explicit selector. -/
syntax (name := waxLiteral) "wax%" ("[" (&"ast" <|> &"core") "]")? term:max : term

@[term_elab waxLiteral]
def elabWaxLiteral : TermElab := fun stx expected => do
  let (chosen, src) ← match stx with
    | `(wax%[ast] $src) => pure (some Backend.ast, src)
    | `(wax%[core] $src) => pure (some Backend.core, src)
    | `(wax% $src) => pure (none, src)
    | _ => throwUnsupportedSyntax
  withRef src do
    let some source := src.raw.isStrLit?
      | throwError "wax%: expected a string literal. For dynamic input start with Full.parseString."
    let backend ← backendFor chosen expected
    match parseString source with
    | .error e =>
      let pos := (FileMap.ofString source).toPosition ⟨e.loc.start⟩
      throwError "wax%: parse at {pos.line}:{pos.column + 1} (UTF-8 bytes [{e.loc.start}, {e.loc.stop})): {e.message}"
    | .ok ast =>
      match backend with
      | .ast => return quoteAst ast
      | .core => lowerCore ast

end Silmaril.Wasm.Wax.Full.Quote
