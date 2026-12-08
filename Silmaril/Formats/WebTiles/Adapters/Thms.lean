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

theorem html_parser_functional :
    Functional htmlParserObj.parse :=
  Silmaril.Proofs.Formats.WebTiles.html_parser_functional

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

end Silmaril.Formats.WebTiles
