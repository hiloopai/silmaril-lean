module

public import Silmaril.Markup.Tile.Svg.Defs
import Silmaril.Proofs.Markup.Tile.Svg

/-!
# HTML and SVG tile profile: contract and compatibility

* `load?_eq_loadWith?`: `load?` is `loadWith? htmlExec`, so existing `load?` results are
  unchanged.
* `entry_eq_html`: for every resource not declared `image/svg+xml`, `markupExec` assembles exactly
  what `htmlExec` assembles, with the HTML kind relabelled (`liftHtml`).
* `entry_unclassified`: a resource declared neither `text/html` nor `image/svg+xml` stays raw in
  every mode. This includes `application/xml`.
* `entry_svg_typed`, `entry_svg_strict_reject` and `entry_svg_rawFallback_reject`: an
  `image/svg+xml` resource is typed by the SVG parser when it accepts. In strict mode a rejection
  is `parseFailed`; under the explicit `Mode.rawFallback` it stays raw.
* `svg_typed_wellFormed`: the bytes of a typed SVG resource are accepted by the XML parser.
* `loadWith?_sound` and `loadWith?_annotated`: a successful load is a producer result plus a
  relational assembly, and keeps every producer resource beside its entry.

No CID validation and no SVG semantics are claimed.
-/

public section

namespace Silmaril.Markup.Tile

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.Tile
open Silmaril.Formats.WebTiles

theorem load?_eq_loadWith? (mode : Mode) (lookup : ResourceLookup) (bytes : Bytes) :
    load? mode lookup bytes =
      (loadWith? htmlExec mode lookup bytes).map (fun l => ⟨l.raw, l.tile⟩) :=
  Proofs.Markup.Tile.Svg.load?_eq_loadWith? mode lookup bytes

theorem loadWith?_sound {E : ExecProfile} {mode : Mode} {lookup : ResourceLookup} {bytes : Bytes}
    {loaded : LoadedWith E} (h : loadWith? E mode lookup bytes = .ok loaded) :
    parseRawTile lookup bytes = .ok loaded.raw ∧
      Assembles E.toProfile mode resolveRaw (inputOf loaded.raw) loaded.tile :=
  Proofs.Markup.Tile.Svg.loadWith?_sound h

theorem loadWith?_annotated {E : ExecProfile} {mode : Mode} {lookup : ResourceLookup}
    {bytes : Bytes} {loaded : LoadedWith E} (h : loadWith? E mode lookup bytes = .ok loaded) :
    loaded.annotated.map (fun x => x.1.ref) = loaded.raw.resources :=
  Proofs.Markup.Tile.Svg.loadWith?_annotated h

theorem loadWith?_producer_error {E : ExecProfile} {mode : Mode} {lookup : ResourceLookup}
    {bytes : Bytes} {e : TileParseError} (h : parseRawTile lookup bytes = .error e) :
    loadWith? E mode lookup bytes = .error (.producer e) :=
  Proofs.Markup.Tile.Svg.loadWith?_producer_error h

namespace Svg

theorem entry_unclassified (mode : Mode) (resource : RawResource)
    (hh : resource.mediaType ≠ some "text/html") (hs : resource.mediaType ≠ some "image/svg+xml") :
    entry? markupExec mode resolveRaw (declare resource) =
      .ok (resource.declaration.path, .raw resource.bytes) :=
  Proofs.Markup.Tile.Svg.entry_unclassified mode resource hh hs

theorem entry_svg_typed (mode : Mode) (resource : RawResource)
    (h : resource.mediaType = some "image/svg+xml") {doc : Silmaril.Formats.Svg.Document}
    (hp : Silmaril.Formats.Svg.parse? resource.bytes = some doc) :
    entry? markupExec mode resolveRaw (declare resource) =
      .ok (resource.declaration.path, .typed ⟨.svg, doc⟩) :=
  Proofs.Markup.Tile.Svg.entry_svg_typed mode resource h hp

theorem entry_svg_strict_reject (resource : RawResource)
    (h : resource.mediaType = some "image/svg+xml")
    (hp : Silmaril.Formats.Svg.parse? resource.bytes = none) :
    entry? markupExec .strict resolveRaw (declare resource) =
      .error (.parseFailed resource.declaration.path) :=
  Proofs.Markup.Tile.Svg.entry_svg_strict_reject resource h hp

theorem entry_svg_rawFallback_reject (resource : RawResource)
    (h : resource.mediaType = some "image/svg+xml")
    (hp : Silmaril.Formats.Svg.parse? resource.bytes = none) :
    entry? markupExec .rawFallback resolveRaw (declare resource) =
      .ok (resource.declaration.path, .raw resource.bytes) :=
  Proofs.Markup.Tile.Svg.entry_svg_rawFallback_reject resource h hp

theorem svg_typed_wellFormed {bytes : Bytes} {doc : Silmaril.Formats.Svg.Document}
    (hp : Silmaril.Formats.Svg.parse? bytes = some doc) :
    accepts Silmaril.Formats.Xml.Adapter.xmlRel bytes :=
  Proofs.Markup.Tile.Svg.svg_typed_wellFormed hp

theorem entry_eq_html (mode : Mode) (resource : RawResource)
    (hs : resource.mediaType ≠ some "image/svg+xml") :
    entry? markupExec mode resolveRaw (declare resource) =
      (entry? htmlExec mode resolveRaw (declare resource)).map
        (fun e => (e.1, liftHtml e.2)) :=
  Proofs.Markup.Tile.Svg.entry_eq_html mode resource hs

end Svg

end Silmaril.Markup.Tile
