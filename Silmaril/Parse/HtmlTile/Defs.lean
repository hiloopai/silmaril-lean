module

public import Silmaril.Formats.Parser.Tile.Defs
public import Silmaril.Parse.Html.Defs

/-!
# The bounded HTML parser as a Web Tiles resource adapter

`Silmaril.Parse.Html.parse?` becomes an object of the relational parser category
(`parserObj`) and a one-kind executable tile profile (`tileProfile`). A resource is classified as
HTML when its declared media type is exactly `text/html`, or, with no declared media type, when
its path is `/` or ends in `.html`. Media-type parameters such as `charset` are not interpreted, so
such resources stay raw. Every other resource stays raw.

The adapter inherits the bounded grammar of `Silmaril.Parse.Html`: it is syntax only, with no
tree builder, character references, scripting, style or rendering.
-/

@[expose] public section

namespace Silmaril.Parse.Html

open Silmaril.Formats.Parser

/-- The bounded HTML fragment parser as an object of the parser category. -/
def parserObj : ParserObj := ParserObj.ofPartial parse?

/-- The single subresource kind of the HTML tile profile. -/
inductive TileKind where
  | html
  deriving DecidableEq, Repr

/-- Classify a declared resource by media type, or by path when no media type is declared. -/
def classifyTile : Option String → String → Option TileKind
  | some mediaType, _ => if mediaType == "text/html" then some .html else none
  | none, path => if path == "/" || path.endsWith ".html" then some .html else none

/-- HTML resources are typed by the bounded parser; other resources stay raw. -/
def tileProfile : Tile.ExecProfile where
  Kind := TileKind
  Ast _ := Document
  parse _ := parse?
  classify := classifyTile

theorem tileProfile_obj (k : TileKind) : tileProfile.toProfile.obj k = parserObj := rfl

end Silmaril.Parse.Html
