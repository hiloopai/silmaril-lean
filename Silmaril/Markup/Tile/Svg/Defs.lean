module

public import Silmaril.Markup.Tile.Defs
public import Silmaril.Formats.Xml.Adapter.Defs

/-!
# An HTML and SVG tile profile

This module adds a second typed resource kind to the Markup tile assembly. It doesn't change
`htmlExec` or `load?`. It composes existing pieces only:

* the bounded HTML parser object `Markup.Html.htmlParserObj` (from `Parse`);
* the SVG parser object `Formats.Xml.Adapter.svgParserObj` (from `Formats`), which reads SVG as
  namespace-well-formed XML whose root is `svg` in the SVG namespace;
* the generic seam `Formats.Parser.Tile` and the MASL producer `Formats.WebTiles.parseRawTile`.

`loadWith? E` is `load?` for any executable profile `E` over the same producer input
(`inputOf`, `resolveRaw`). `load?` is `loadWith? htmlExec` up to the result record
(`load?_eq_loadWith?`).

## Classification of `markupExec`

Only the exact declared media type is used. Parameters such as `charset` aren't interpreted, and
the path is ignored.

| declared media type | kind | parser |
| --- | --- | --- |
| `text/html` | `html` | `Parse.Html.parse?` (as in `htmlExec`) |
| `image/svg+xml` | `svg` | `Formats.Svg.parse?` |
| anything else, including `application/xml`, `text/xml` and none | unclassified, raw | none |

Generic XML is deliberately not typed by this profile: an `application/xml` resource stays raw
even when it is well-formed. An `image/svg+xml` resource that the SVG parser rejects is a
rejection. Examples are bytes that aren't namespace-well-formed XML, a root other than SVG-namespace
`svg`, UTF-16 input, or anything else outside the XML parser's limits. Such a resource is
`parseFailed` in strict mode and stays raw only under the explicit `Mode.rawFallback`. There is
no SVG rendering, styling, scripting or reference resolution.
-/

@[expose] public section

namespace Silmaril.Markup.Tile

open Silmaril.Formats.Parser.Tile
open Silmaril.Formats.WebTiles

/-- A loaded tile for any executable profile: the producer's raw tile and the assembled tile. -/
structure LoadedWith (E : ExecProfile) where
  raw : RawTile
  tile : Manifest E.toProfile

/-- `load?` for an arbitrary executable profile over the same producer input. -/
def loadWith? (E : ExecProfile) (mode : Mode) (lookup : ResourceLookup) (bytes : Bytes) :
    Except LoadError (LoadedWith E) :=
  match parseRawTile lookup bytes with
  | .error e => .error (.producer e)
  | .ok raw =>
      match assembleWith? E mode resolveRaw (inputOf raw) with
      | .error e => .error (.assembly e)
      | .ok tile => .ok ⟨raw, tile⟩

/-- Every declaration (with its producer resource) beside its assembled resource. -/
def LoadedWith.annotated {E : ExecProfile} (loaded : LoadedWith E) :
    List (Declared RawResource × Silmaril.Semantics.WebTiles.SubresourceAst (Typed E.toProfile)) :=
  annotate (inputOf loaded.raw) loaded.tile

namespace Svg

/-- The resource kinds of the HTML and SVG profile. -/
inductive Kind where
  | html
  | svg
  deriving DecidableEq, Repr

/-- The declared media type that selects the SVG kind. -/
def svgMediaType : String := "image/svg+xml"

/-- The AST of each kind. -/
def Ast : Kind → Type
  | .html => Silmaril.Parse.Html.Document
  | .svg => Silmaril.Formats.Svg.Document

/-- The parser of each kind. -/
def parse : (k : Kind) → Bytes → Option (Ast k)
  | .html => Silmaril.Parse.Html.parse?
  | .svg => Silmaril.Formats.Svg.parse?

/-- Classify by the exact declared media type; see the module table. -/
def classify (mediaType : Option String) (_path : String) : Option Kind :=
  if mediaType == some Silmaril.Markup.WebTiles.htmlResourceParser.mediaType then some .html
  else if mediaType == some svgMediaType then some .svg
  else none

/-- HTML and SVG resources are typed; every other resource stays raw. -/
def markupExec : ExecProfile where
  Kind := Kind
  Ast := Ast
  parse := parse
  classify := classify

theorem markupExec_obj_html : markupExec.toProfile.obj .html = Silmaril.Markup.Html.htmlParserObj :=
  rfl

theorem markupExec_obj_svg :
    markupExec.toProfile.obj .svg = Silmaril.Formats.Xml.Adapter.svgParserObj := rfl

/-- Embed an HTML-profile resource into the HTML and SVG profile. -/
def liftHtml : Silmaril.Semantics.WebTiles.SubresourceAst (Typed htmlExec.toProfile) →
    Silmaril.Semantics.WebTiles.SubresourceAst (Typed markupExec.toProfile)
  | .raw bytes => .raw bytes
  | .typed ⟨_, document⟩ => .typed ⟨.html, document⟩

end Svg

end Silmaril.Markup.Tile
