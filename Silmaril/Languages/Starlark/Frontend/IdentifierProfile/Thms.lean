module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.IdentifierProfile

public section

namespace Silmaril.Languages.Starlark.Frontend

/-- The opt-in name policy never excludes a legacy ASCII identifier. -/
theorem pinnedGo_admits_legacy_identifier (name : String) (legacy : isAsciiIdentifier name = true) :
    isAsciiIdentifierWith .pinnedGo name = true :=
  Proofs.Languages.Starlark.Frontend.identifier_admitted name legacy

/-- Successful legacy lexing retains the same tokens, with the same spans. -/
theorem pinnedGo_lex_refines {source : String} {tokens : List Token} (legacy : lex source = .ok tokens) :
    lexWith .pinnedGo source = .ok tokens :=
  Proofs.Languages.Starlark.Frontend.lex_refines legacy

theorem pinnedGo_lexUtf8_refines {bytes : ByteArray} {tokens : List Token}
    (legacy : lexUtf8 bytes = .ok tokens) : lexUtf8With .pinnedGo bytes = .ok tokens :=
  Proofs.Languages.Starlark.Frontend.lexUtf8_refines legacy

/-- Every successfully parsed legacy file is retained, including quoted export
and local alias spans. This is a success refinement, not equality of refusals. -/
theorem pinnedGo_parseFileUtf8_refines {bytes : ByteArray} {commands : List LocatedFileCommand}
    (legacy : parseFileUtf8 bytes = .ok commands) : parseFileUtf8With .pinnedGo bytes = .ok commands :=
  Proofs.Languages.Starlark.Frontend.parseFileUtf8_refines legacy

theorem pinnedGo_parseUtf8_refines {bytes : ByteArray} {parsed : Module.ParsedModule}
    (legacy : Module.parseUtf8 bytes = .ok parsed) : Module.parseUtf8With .pinnedGo bytes = .ok parsed :=
  Proofs.Languages.Starlark.Frontend.parseUtf8_refines legacy

/-- Once common syntax normalizes, both paths use the same resolver and exact
runtime/validation result, including residual state. -/
theorem pinnedGo_runUtf8_refines {bytes : ByteArray} {parsed : Module.ParsedModule}
    (legacy : Module.parseUtf8 bytes = .ok parsed) (profile : Functions.Lowering.Resolve.Profile := {}) :
    Module.runUtf8With .pinnedGo bytes profile = Module.runUtf8 bytes profile :=
  Proofs.Languages.Starlark.Frontend.runUtf8_refines legacy profile

end Silmaril.Languages.Starlark.Frontend
