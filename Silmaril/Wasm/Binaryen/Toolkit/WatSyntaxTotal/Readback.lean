module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatRender
public import Silmaril.Formats.SExp.EncodingWatFullLexer
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource

@[expose] public section

/-! The executable Core WAT read-back path for canonical syntax. -/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- Read a canonical module rendering through the executable WAT lexer and source parser. -/
def canonicalReadback? (m : Wasm.Module) : Option Wasm.Module := do
  let tree ← moduleSyntax? m
  let text ← renderWatDocument? tree
  let parsed ← sexpWatFullExec? .core3 text
  Wat.parseSupported? parsed

/-- Exact parser-completeness obligation for a named module subprofile. -/
def CanonicalTreeParserComplete (P : Wasm.Module → Prop) : Prop :=
  ∀ ⦃m x⦄, P m → moduleSyntax? m = some x →
    ∃ m', Wat.parseSupported? x = some m'

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
