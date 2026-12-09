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

theorem maslInputOf_projection (name : String) (declarations : List MaslDeclaration) :
    (maslInputOf name declarations).name = name ∧
    (maslInputOf name declarations).declared.map (·.path) = declarations.map (·.path) ∧
    (maslInputOf name declarations).declared.map (·.ref) = declarations.map (·.cid) ∧
    (maslInputOf name declarations).declared.map (·.mediaType) =
      declarations.map (·.mediaType) := by
  simp [maslInputOf, maslInputDeclarationOf, Function.comp_def]

theorem parseMasl_retains {bytes : Bytes} {tile : MaslTile} (h : parseMasl bytes = .ok tile) :
    tile.manifestBytes = bytes ∧
    tile.declarations = tile.manifest.val.resources.map maslDeclarationOf ∧
    tile.input = maslInputOf tile.input.name tile.declarations := by
  unfold parseMasl at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨rfl, rfl, rfl⟩
    · cases h

end Silmaril.Proofs.Formats.WebTiles
