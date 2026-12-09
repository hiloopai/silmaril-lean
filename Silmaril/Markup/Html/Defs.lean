module

public import Silmaril.Formats.Parser.Defs
public import Silmaril.Parse.Html.Defs

/-! # The bounded HTML parser as a parser object

`htmlParserObj` is the single parser-category object for the bounded HTML
fragment parser `Silmaril.Parse.Html.parse?`: the graph relation of that partial
function, `Formats.Parser.ofPartial Html.parse?`. The parser is unchanged and
keeps its limits (no tree builder, no character references, no comments or
declarations, case-sensitive names; see `Silmaril.Parse.Html.Defs`).

It lives in the `Markup` leaf region because the parser is in `Parse` and the
interface is in `Formats`, and neither region imports the other. Web Tiles typing
(`Silmaril.Markup.WebTiles`) and the XML comparison (`Silmaril.Markup.Compare`)
both use this object.
-/

@[expose] public section

namespace Silmaril.Markup.Html

open Silmaril.Formats.Parser

/-- The bounded HTML parser as a relation: `htmlRel bytes d ↔ Html.parse? bytes = some d`. -/
def htmlRel : ParseRel Silmaril.Parse.Html.Document := ofPartial Silmaril.Parse.Html.parse?

/-- The bounded HTML parser as an object of the parser category. -/
def htmlParserObj : ParserObj := ⟨Silmaril.Parse.Html.Document, htmlRel⟩

end Silmaril.Markup.Html
