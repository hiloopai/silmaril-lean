module

public import Silmaril.Formats.WebTiles.Adapters.Defs
import Silmaril.Formats.Parser.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.WebTiles

open Silmaril.Formats.Parser
open Silmaril.Formats.WebTiles

universe u

theorem raw_parser_functional (lookup : ResourceLookup) :
    Functional (rawParserObj lookup).parse := by
  exact partial_functional (fun bytes => (parseRawTile lookup bytes).toOption)

theorem html_parser_functional :
    Functional htmlParserObj.parse := by
  exact partial_functional Silmaril.Parse.Html.parse?

theorem typed_failure_is_rejection {Ast : Type u}
    (parser : TypedResourceParser Ast) (resource : RawResource)
    (hmedia : resource.mediaType = some parser.mediaType)
    (hparse : parser.parse resource.bytes = none) :
    adaptResource (.parseTyped parser) resource =
      .error (.parseFailed resource.declaration.path parser.mediaType) := by
  simp [adaptResource, hmedia, hparse]

theorem raw_mode_preserves_bytes {Ast : Type u}
    (resource : RawResource) :
    adaptResource (.preserveRaw : ResourceMode Ast) resource = .ok (.raw resource.bytes) := by
  rfl

end Silmaril.Proofs.Formats.WebTiles
