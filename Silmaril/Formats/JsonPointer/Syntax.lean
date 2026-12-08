module

public import Silmaril.Formats.JsonPointer.Defs
public meta import Silmaril.Formats.JsonPointer.Defs
public meta import Lean

/-!
# Compile-time RFC 6901 JSON Pointer literals and certified macros

Provides scoped compile-time JSON Pointer literals under
`Silmaril.Formats.JsonPointer.Syntax` (`open scoped Silmaril.Formats.JsonPointer.Syntax`):

* `jptr"<pointer>"`: parses `<pointer>` at elaboration time using `parse`, reporting
  exact `ParseError` diagnostics at the literal site and emitting a pre-parsed
  `JsonPointer` (or `ParsedPointer` when expected type is `ParsedPointer`).
* `jptr_cert"<pointer>"`: emits a `ParsedPointer` bundling the source string, pre-parsed
  `JsonPointer`, and a kernel-checked `rfl` certificate `parse source = .ok pointer`.
* `jptr_frag"<fragment>"` / `jptr_frag_cert"<fragment>"`: compile-time RFC 6901 §6
  URI fragment identifier literals (`#...`), reporting exact `UriFragmentError` diagnostics
  and emitting `JsonPointer` or kernel-certified `ParsedUriFragment`.
* `jptr_str"<json-string>"` / `jptr_str_cert"<json-string>"`: compile-time RFC 6901 §5
  JSON string literal pointers (`"..."`), reporting exact `JsonStringPointerError`
  diagnostics and emitting `JsonPointer` or kernel-certified `ParsedJsonStringPointer`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer

/-- A plain RFC 6901 §3 JSON Pointer bundled with a kernel-checked parse certificate. -/
structure ParsedPointer where
  source : String
  pointer : JsonPointer
  parse_eq : parse source = .ok pointer

/-- An RFC 6901 §6 URI fragment identifier bundled with a kernel-checked parse certificate. -/
structure ParsedUriFragment where
  source : String
  pointer : JsonPointer
  parse_eq : parseUriFragment source = .ok pointer

/-- An RFC 6901 §5 JSON string literal pointer bundled with a kernel-checked parse certificate. -/
structure ParsedJsonStringPointer where
  source : String
  pointer : JsonPointer
  parse_eq : parseJsonStringLiteral source = .ok pointer

namespace Syntax

open Lean Elab Term Parser

private meta def quoteStringList : List String → Lean.Expr
  | [] => Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``String)
  | s :: ss =>
    Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero])
      (Lean.mkConst ``String) (Lean.toExpr s) (quoteStringList ss)

private meta def quoteJsonPointer (ptr : JsonPointer) : Lean.Expr :=
  Lean.mkApp (Lean.mkConst ``JsonPointer.mk) (quoteStringList ptr.tokens)

private meta def mkCertApp (certCtor errConst : Lean.Name) (src : String) (ptr : JsonPointer) :
    Lean.Expr :=
  let qPtr := quoteJsonPointer ptr
  let errTy := Lean.mkConst errConst
  let ptrTy := Lean.mkConst ``JsonPointer
  let exceptTy := Lean.mkApp2 (Lean.mkConst ``Except [Lean.Level.zero, Lean.Level.zero])
    errTy ptrTy
  let okExpr := Lean.mkApp3 (Lean.mkConst ``Except.ok [Lean.Level.zero, Lean.Level.zero])
    errTy ptrTy qPtr
  let rflProof := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.succ Lean.Level.zero])
    exceptTy okExpr
  Lean.mkApp3 (Lean.mkConst certCtor) (Lean.toExpr src) qPtr rflProof

/-- Scoped plain RFC 6901 §3 pointer literal (`jptr"/a~1b"`). -/
@[scoped term_parser high] meta def jptrLit := leading_parser:maxPrec
  atomic (nonReservedSymbol "jptr" true >> checkNoWsBefore >> strLit)

/-- Scoped kernel-certified plain RFC 6901 §3 pointer literal (`jptr_cert"/a~1b"`). -/
@[scoped term_parser high] meta def jptrCertLit := leading_parser:maxPrec
  atomic (nonReservedSymbol "jptr_cert" true >> checkNoWsBefore >> strLit)

/-- Scoped RFC 6901 §6 URI fragment literal (`jptr_frag"#/c%25d"`). -/
@[scoped term_parser high] meta def jptrFragLit := leading_parser:maxPrec
  atomic (nonReservedSymbol "jptr_frag" true >> checkNoWsBefore >> strLit)

/-- Scoped kernel-certified RFC 6901 §6 URI fragment literal (`jptr_frag_cert"#/c%25d"`). -/
@[scoped term_parser high] meta def jptrFragCertLit := leading_parser:maxPrec
  atomic (nonReservedSymbol "jptr_frag_cert" true >> checkNoWsBefore >> strLit)

/-- Scoped RFC 6901 §5 JSON string pointer literal (`jptr_str"\"/a~1b\""`). -/
@[scoped term_parser high] meta def jptrStrLit := leading_parser:maxPrec
  atomic (nonReservedSymbol "jptr_str" true >> checkNoWsBefore >> strLit)

/-- Scoped kernel-certified RFC 6901 §5 JSON string pointer literal (`jptr_str_cert"\"/a~1b\""`). -/
@[scoped term_parser high] meta def jptrStrCertLit := leading_parser:maxPrec
  atomic (nonReservedSymbol "jptr_str_cert" true >> checkNoWsBefore >> strLit)

/-- Elaborate `jptr"..."` to `ParsedPointer` (when expected) or `JsonPointer` (default),
rejecting RFC 6901 §3 syntax errors at elaboration time. -/
@[term_elab jptrLit]
meta def elabJptrLit : TermElab := fun stx expectedType? => do
  let lit := stx[1]
  let some text := lit.isStrLit? | throwUnsupportedSyntax
  match parse text with
  | .error err => throwErrorAt lit m!"invalid RFC 6901 JSON Pointer: {repr err}"
  | .ok ptr =>
    let wantCert ← match expectedType? with
      | some ty => Lean.withoutModifyingState <|
          Lean.Meta.isDefEq ty (Lean.mkConst ``ParsedPointer)
      | none => pure false
    if wantCert then
      pure (mkCertApp ``ParsedPointer.mk ``ParseError text ptr)
    else
      pure (quoteJsonPointer ptr)

/-- Elaborate `jptr_cert"..."` to a `ParsedPointer` whose `parse_eq` proof is kernel-checked. -/
@[term_elab jptrCertLit]
meta def elabJptrCertLit : TermElab := fun stx _expectedType? => do
  let lit := stx[1]
  let some text := lit.isStrLit? | throwUnsupportedSyntax
  match parse text with
  | .error err => throwErrorAt lit m!"invalid RFC 6901 JSON Pointer: {repr err}"
  | .ok ptr => pure (mkCertApp ``ParsedPointer.mk ``ParseError text ptr)

/-- Elaborate `jptr_frag"..."` to `ParsedUriFragment` (when expected) or `JsonPointer` (default),
rejecting RFC 6901 §6 URI fragment errors at elaboration time. -/
@[term_elab jptrFragLit]
meta def elabJptrFragLit : TermElab := fun stx expectedType? => do
  let lit := stx[1]
  let some text := lit.isStrLit? | throwUnsupportedSyntax
  match parseUriFragment text with
  | .error err => throwErrorAt lit m!"invalid RFC 6901 URI fragment pointer: {repr err}"
  | .ok ptr =>
    let wantCert ← match expectedType? with
      | some ty => Lean.withoutModifyingState <|
          Lean.Meta.isDefEq ty (Lean.mkConst ``ParsedUriFragment)
      | none => pure false
    if wantCert then
      pure (mkCertApp ``ParsedUriFragment.mk ``UriFragmentError text ptr)
    else
      pure (quoteJsonPointer ptr)

/-- Elaborate `jptr_frag_cert"..."` to a `ParsedUriFragment` with a kernel-checked certificate. -/
@[term_elab jptrFragCertLit]
meta def elabJptrFragCertLit : TermElab := fun stx _expectedType? => do
  let lit := stx[1]
  let some text := lit.isStrLit? | throwUnsupportedSyntax
  match parseUriFragment text with
  | .error err => throwErrorAt lit m!"invalid RFC 6901 URI fragment pointer: {repr err}"
  | .ok ptr => pure (mkCertApp ``ParsedUriFragment.mk ``UriFragmentError text ptr)

/-- Elaborate `jptr_str"..."` to `ParsedJsonStringPointer` (when expected) or `JsonPointer`
(default), rejecting RFC 6901 §5 JSON string literal errors at elaboration time. -/
@[term_elab jptrStrLit]
meta def elabJptrStrLit : TermElab := fun stx expectedType? => do
  let lit := stx[1]
  let some text := lit.isStrLit? | throwUnsupportedSyntax
  match parseJsonStringLiteral text with
  | .error err => throwErrorAt lit m!"invalid RFC 6901 JSON string pointer: {repr err}"
  | .ok ptr =>
    let wantCert ← match expectedType? with
      | some ty => Lean.withoutModifyingState <|
          Lean.Meta.isDefEq ty (Lean.mkConst ``ParsedJsonStringPointer)
      | none => pure false
    if wantCert then
      pure (mkCertApp ``ParsedJsonStringPointer.mk ``JsonStringPointerError text ptr)
    else
      pure (quoteJsonPointer ptr)

/-- Elaborate `jptr_str_cert"..."` to a `ParsedJsonStringPointer` with a kernel-checked certificate. -/
@[term_elab jptrStrCertLit]
meta def elabJptrStrCertLit : TermElab := fun stx _expectedType? => do
  let lit := stx[1]
  let some text := lit.isStrLit? | throwUnsupportedSyntax
  match parseJsonStringLiteral text with
  | .error err => throwErrorAt lit m!"invalid RFC 6901 JSON string pointer: {repr err}"
  | .ok ptr => pure (mkCertApp ``ParsedJsonStringPointer.mk ``JsonStringPointerError text ptr)

end Syntax

end Silmaril.Formats.JsonPointer
