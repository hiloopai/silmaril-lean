module

public import Silmaril.Markup.Tile.Defs
import Silmaril.Proofs.Markup.Tile

/-!
# HTML tile assembly: contract and producer link

The generic contract of `Silmaril.Formats.Parser.Tile`, specialised to HTML over the MASL
producer's resources:

* a resource whose media type is not `text/html` stays raw in every mode (`entry_unclassified`);
* in strict mode a `text/html` resource the bounded parser rejects is `parseFailed`
  (`entry_strict_reject`, the seam's form of `Markup.WebTiles.html_failure_is_rejection`);
* `Mode.rawFallback` is the explicit opt-in that keeps it raw (`entry_rawFallback_reject`);
* a typed result of `adaptResource` with `htmlResourceParser` is the typed entry of the seam
  (`entry_of_adaptResource`).

`load?_sound` splits a successful load into the producer result and a relational assembly, and
`load?_annotated` shows every producer resource (path, CID, metadata, media type, bytes) stays
beside its assembled entry. No CID validation is claimed.
-/

public section

namespace Silmaril.Markup.Tile

open Silmaril.Formats.Parser.Tile
open Silmaril.Formats.WebTiles

theorem entry_unclassified (mode : Mode) (resource : RawResource)
    (h : resource.mediaType ≠ some "text/html") :
    entry? htmlExec mode resolveRaw (declare resource) =
      .ok (resource.declaration.path, .raw resource.bytes) :=
  Proofs.Markup.Tile.entry_unclassified mode resource h

theorem entry_strict_reject (resource : RawResource) (h : resource.mediaType = some "text/html")
    (hparse : Silmaril.Parse.Html.parse? resource.bytes = none) :
    entry? htmlExec .strict resolveRaw (declare resource) =
      .error (.parseFailed resource.declaration.path) :=
  Proofs.Markup.Tile.entry_strict_reject resource h hparse

theorem entry_rawFallback_reject (resource : RawResource)
    (h : resource.mediaType = some "text/html")
    (hparse : Silmaril.Parse.Html.parse? resource.bytes = none) :
    entry? htmlExec .rawFallback resolveRaw (declare resource) =
      .ok (resource.declaration.path, .raw resource.bytes) :=
  Proofs.Markup.Tile.entry_rawFallback_reject resource h hparse

theorem entry_of_adaptResource (mode : Mode) (resource : RawResource)
    (doc : Silmaril.Parse.Html.Document)
    (h : adaptResource (.parseTyped Silmaril.Markup.WebTiles.htmlResourceParser) resource =
      .ok (.typed doc)) :
    entry? htmlExec mode resolveRaw (declare resource) =
      .ok (resource.declaration.path, .typed ⟨.html, doc⟩) :=
  Proofs.Markup.Tile.entry_of_adaptResource mode resource doc h

theorem inputOf_refs (raw : RawTile) : (inputOf raw).declared.map Declared.ref = raw.resources :=
  Proofs.Markup.Tile.inputOf_refs raw

theorem load?_producer_error {mode : Mode} {lookup : ResourceLookup} {bytes : Bytes}
    {e : TileParseError} (h : parseRawTile lookup bytes = .error e) :
    load? mode lookup bytes = .error (.producer e) :=
  Proofs.Markup.Tile.load?_producer_error h

theorem load?_sound {mode : Mode} {lookup : ResourceLookup} {bytes : Bytes} {loaded : Loaded}
    (h : load? mode lookup bytes = .ok loaded) :
    parseRawTile lookup bytes = .ok loaded.raw ∧
      Assembles htmlExec.toProfile mode resolveRaw (inputOf loaded.raw) loaded.tile :=
  Proofs.Markup.Tile.load?_sound h

theorem load?_annotated {mode : Mode} {lookup : ResourceLookup} {bytes : Bytes} {loaded : Loaded}
    (h : load? mode lookup bytes = .ok loaded) :
    loaded.annotated.map (fun x => x.1.ref) = loaded.raw.resources :=
  Proofs.Markup.Tile.load?_annotated h

end Silmaril.Markup.Tile
