module

public import Silmaril.Formats.WebTiles.Adapters.Defs
public import Silmaril.Markup.Html.Defs

/-! # HTML-specific Web Tiles glue

The generic Web Tiles adapter API (`Silmaril.Formats.WebTiles`: raw tiles,
`TypedResourceParser`, `ResourceMode`, `adaptResource`) stays in `Formats`.
Only the HTML instance lives here, because it needs the bounded HTML parser
from `Parse`. Its parser is the parser of `Markup.Html.htmlParserObj`.

Migration: `Silmaril.Formats.WebTiles.htmlResourceParser` is now
`Silmaril.Markup.WebTiles.htmlResourceParser`, and
`Silmaril.Formats.WebTiles.htmlParserObj` is `Silmaril.Markup.Html.htmlParserObj`.
-/

@[expose] public section

namespace Silmaril.Markup.WebTiles

open Silmaril.Formats.WebTiles

/-- Typed Web Tiles resources of media type `text/html`, read by the bounded HTML parser. -/
def htmlResourceParser : TypedResourceParser Silmaril.Parse.Html.Document :=
  { mediaType := "text/html"
    parse := Silmaril.Parse.Html.parse? }

end Silmaril.Markup.WebTiles
