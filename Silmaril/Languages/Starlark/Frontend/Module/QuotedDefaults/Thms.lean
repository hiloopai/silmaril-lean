module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
public import Silmaril.Languages.Starlark.Functions.Denotation.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.QuotedDefaults

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

open Silmaril.Proofs.Languages.Starlark.Frontend.QuotedDefaults

/-- Previously accepted files retain their exact normalized commands and spans. -/
theorem parseUtf8WithQuotedDefaults_retains {profile : FileProfile} {source : ByteArray} {parsed : ParsedModule}
    (accepted : parseUtf8WithProfile profile source = .ok parsed) :
    parseUtf8WithQuotedDefaults profile source = .ok parsed := parse_retains accepted

/-- Retained intake results produce the same outcome, including the reached state. -/
theorem runUtf8WithQuotedDefaults_retains {profile : FileProfile} {source : ByteArray} {parsed : ParsedModule}
    (accepted : parseUtf8WithProfile profile source = .ok parsed) (resolve : Functions.Lowering.Resolve.Profile) :
    runUtf8WithQuotedDefaults profile source resolve = runUtf8WithProfile profile source resolve := by
  rw [runUtf8WithQuotedDefaults, runUtf8WithProfile, parse_retains accepted, accepted]

/-- Previously accepted finite catalogs retain the same linked table and label graph. -/
theorem Loader.prepareWithQuotedDefaults_retains {profile : FileProfile} {sources : Array Loader.TextEntry}
    {prepared : Loader.Prepared} (accepted : Loader.prepareWithProfile profile sources = .ok prepared) :
    Loader.prepareWithQuotedDefaults profile sources = .ok prepared := prepare_retains accepted

/-- The literal retains its full source span and contributes an ordinary text
expression (not a call plan) at the parameter's definition site. -/
theorem quotedTextParameter {literal delimiter : Token} {text : String} {parameter : LocatedParameter}
    (kind : literal.kind = .plainString text ∨ literal.kind = .decodedString text)
    (boundary : delimiter.kind = .symbol "," ∨ delimiter.kind = .symbol ")")
    (present : parameter.defaultValue = some (.string literal.span text)) :
    literal.quotedDefault? delimiter = some (.string literal.span text) ∧
    lowerParameter parameter = .ok (⟨parameter.name, some (.plain (.string text))⟩, []) :=
  ⟨by rcases kind with h | h <;> rcases boundary with b | b <;> simp [Token.quotedDefault?, Token.stringOperand?, h, b],
    lower_plain present (lowerOperand_string _ _)⟩

/-- A bytes token preserves its payload and never goes through ordinary text. -/
theorem quotedBytesParameter {literal delimiter : Token} {bytes : Array UInt8} {parameter : LocatedParameter}
    (kind : literal.kind = .decodedBytes bytes)
    (boundary : delimiter.kind = .symbol "," ∨ delimiter.kind = .symbol ")")
    (present : parameter.defaultValue = some (.bytes literal.span bytes)) :
    literal.quotedDefault? delimiter = some (.bytes literal.span bytes) ∧
    lowerParameter parameter = .ok (⟨parameter.name, some (.plain (.bytes bytes))⟩, []) :=
  ⟨by rcases boundary with h | h <;> simp [Token.quotedDefault?, Token.stringOperand?, Token.bytesOperand?, kind, h],
    lower_plain present (lowerOperand_bytes _ _)⟩

open Functions Lists Iteration in
/-- A header of resolved quoted constants reaches closure creation (or its
failure) with the original state and exact values in signature order. -/
theorem quotedDefinition_exact (program : Program) (available : List DeclarationId) (target : Binding)
    (id : DeclarationId) (state : State) (values : List (String ⊕ Array UInt8))
    (defaults : defaultOperands program id = values.map fun value =>
      .atom (value.elim Code.string Code.bytes)) :
    denoteBody program available (.define target id) state =
      define program target id (values.map fun value => value.elim Value.string Value.bytes) state :=
  define_exact program available target id state values defaults

end Silmaril.Languages.Starlark.Frontend.Module
