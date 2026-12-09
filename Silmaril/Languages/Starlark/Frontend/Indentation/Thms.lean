module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.Indentation

public section

namespace Silmaril.Languages.Starlark.Frontend

/-- The raw-column accumulator computes the pinned width judgment for valid prefixes. -/
theorem Indentation.countsFrom_iff (raw : Nat) (chars : List Char) (n : Nat)
    (valid : ∀ c ∈ chars, c = ' ' ∨ c = '\t') :
    Indentation.CountsFrom raw chars n ↔ Indentation.goWidthFrom raw 0 chars = n :=
  Proofs.Languages.Starlark.Frontend.Indentation.counts_iff raw chars n valid

theorem Indentation.width_retains {chars : List Char} {n : Nat}
    (accepted : Indentation.width .spaceOnly chars = some n) : Indentation.width .pinnedGo chars = some n :=
  Proofs.Languages.Starlark.Frontend.Indentation.width_retains accepted

/-- Successful space-only lexing retains exactly the same tokens and source spans. -/
theorem lexWithIndentation_retains {identifiers : IdentifierProfile} {source : String}
    {tokens : List Token} (accepted : lexWith identifiers source = .ok tokens) :
    lexWithIndentation identifiers .pinnedGo source = .ok tokens :=
  Proofs.Languages.Starlark.Frontend.Indentation.lex_retains accepted

theorem lexUtf8WithIndentation_retains {identifiers : IdentifierProfile} {bytes : ByteArray}
    {tokens : List Token} (accepted : lexUtf8With identifiers bytes = .ok tokens) :
    lexUtf8WithIndentation identifiers .pinnedGo bytes = .ok tokens :=
  Proofs.Languages.Starlark.Frontend.Indentation.lexUtf8_retains accepted

theorem parseFileUtf8WithProfile_indent_retains {identifiers : IdentifierProfile} {fields : Bool}
    {bytes : ByteArray} {commands : List LocatedFileCommand}
    (accepted : parseFileUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes = .ok commands) :
    parseFileUtf8WithProfile ⟨identifiers, .pinnedGo, fields⟩ bytes = .ok commands :=
  Proofs.Languages.Starlark.Frontend.Indentation.parseFile_retains accepted

theorem Module.parseUtf8WithProfile_spaceOnly (identifiers : IdentifierProfile) (fields : Bool) (bytes : ByteArray) :
    Module.parseUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes =
      if fields then Module.parseUtf8WithFields identifiers bytes else Module.parseUtf8With identifiers bytes :=
  Proofs.Languages.Starlark.Frontend.Indentation.spaceOnly_eq identifiers fields bytes

theorem Module.parseUtf8WithProfile_indent_retains {identifiers : IdentifierProfile} {fields : Bool}
    {bytes : ByteArray} {parsed : Module.ParsedModule}
    (accepted : Module.parseUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes = .ok parsed) :
    Module.parseUtf8WithProfile ⟨identifiers, .pinnedGo, fields⟩ bytes = .ok parsed :=
  Proofs.Languages.Starlark.Frontend.Indentation.parse_retains accepted

/-- Both indentation policies have the exact same run result on normalized shared syntax. -/
theorem Module.runUtf8WithProfile_indent_retains {identifiers : IdentifierProfile} {fields : Bool}
    {bytes : ByteArray} {parsed : Module.ParsedModule}
    (accepted : Module.parseUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes = .ok parsed)
    (resolve : Functions.Lowering.Resolve.Profile := {}) :
    Module.runUtf8WithProfile ⟨identifiers, .pinnedGo, fields⟩ bytes resolve =
      Module.runUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes resolve :=
  Proofs.Languages.Starlark.Frontend.Indentation.run_retains accepted resolve

/-- A successfully prepared graph retains the exact linked program, sources, and label tables. -/
theorem Module.Loader.prepareWithProfile_indent_retains {identifiers : IdentifierProfile} {fields : Bool}
    {sources : Array Module.Loader.TextEntry} {prepared : Module.Loader.Prepared}
    (accepted : Module.Loader.prepareWithProfile ⟨identifiers, .spaceOnly, fields⟩ sources = .ok prepared) :
    Module.Loader.prepareWithProfile ⟨identifiers, .pinnedGo, fields⟩ sources = .ok prepared :=
  Proofs.Languages.Starlark.Frontend.Indentation.prepare_retains accepted

end Silmaril.Languages.Starlark.Frontend
