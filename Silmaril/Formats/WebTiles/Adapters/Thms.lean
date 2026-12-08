module

public import Silmaril.Formats.WebTiles.Adapters.Defs
import Silmaril.Proofs.Formats.WebTiles.Adapters

/-! # Web Tiles parser adapter theorems

The theorems cover relational parser functionality and the explicit raw-versus-typed boundary.
Acquisition, CID integrity, CAR membership, and AT blob verification remain caller obligations.
-/

@[expose] public section

namespace Silmaril.Formats.WebTiles

universe u

open Silmaril.Formats.Parser

theorem raw_parser_functional (lookup : ResourceLookup) :
    Functional (rawParserObj lookup).parse :=
  Silmaril.Proofs.Formats.WebTiles.raw_parser_functional lookup

theorem typed_failure_is_rejection {Ast : Type u}
    (parser : TypedResourceParser Ast) (resource : RawResource)
    (hmedia : resource.mediaType = some parser.mediaType)
    (hparse : parser.parse resource.bytes = none) :
    adaptResource (.parseTyped parser) resource =
      .error (.parseFailed resource.declaration.path parser.mediaType) :=
  Silmaril.Proofs.Formats.WebTiles.typed_failure_is_rejection parser resource hmedia hparse

theorem raw_mode_preserves_bytes {Ast : Type u}
    (resource : RawResource) :
    adaptResource (.preserveRaw : ResourceMode Ast) resource = .ok (.raw resource.bytes) :=
  Silmaril.Proofs.Formats.WebTiles.raw_mode_preserves_bytes resource

/-- The generic input keeps the tile name and each declaration's path, CID (as resolver key) and
    declared media type, in order. Only string-valued metadata entries are projected; the complete
    metadata stays in `MaslDeclaration.metadata`. -/
theorem maslInputOf_projection (name : String) (declarations : List MaslDeclaration) :
    (maslInputOf name declarations).name = name ∧
    (maslInputOf name declarations).declared.map (·.path) = declarations.map (·.path) ∧
    (maslInputOf name declarations).declared.map (·.ref) = declarations.map (·.cid) ∧
    (maslInputOf name declarations).declared.map (·.mediaType) =
      declarations.map (·.mediaType) :=
  Silmaril.Proofs.Formats.WebTiles.maslInputOf_projection name declarations

/-- A produced `MaslTile` retains the input bytes, one declaration per validated MASL resource,
    and an `input` that is exactly the projection of those declarations. No resource is acquired. -/
theorem parseMasl_retains {bytes : Bytes} {tile : MaslTile} (h : parseMasl bytes = .ok tile) :
    tile.manifestBytes = bytes ∧
    tile.declarations = tile.manifest.val.resources.map maslDeclarationOf ∧
    tile.input = maslInputOf tile.input.name tile.declarations :=
  Silmaril.Proofs.Formats.WebTiles.parseMasl_retains h

end Silmaril.Formats.WebTiles
