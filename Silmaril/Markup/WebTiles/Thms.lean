module

public import Silmaril.Markup.WebTiles.Defs
public import Silmaril.Formats.WebTiles.Adapters.Thms

/-! # Facts about the HTML Web Tiles glue -/

public section

namespace Silmaril.Markup.WebTiles

open Silmaril.Formats.Parser
open Silmaril.Formats.WebTiles

/-- The typed resource parser and the HTML parser object are the same relation. -/
theorem htmlParserObj_eq_resourceParser :
    Silmaril.Markup.Html.htmlParserObj.parse = ofPartial htmlResourceParser.parse := rfl

theorem htmlResourceParser_mediaType : htmlResourceParser.mediaType = "text/html" := rfl

/-- A `text/html` resource the bounded HTML parser rejects is an explicit error,
    never raw bytes. -/
theorem html_failure_is_rejection (resource : RawResource)
    (hmedia : resource.mediaType = some "text/html")
    (hparse : Silmaril.Parse.Html.parse? resource.bytes = none) :
    adaptResource (.parseTyped htmlResourceParser) resource =
      .error (.parseFailed resource.declaration.path "text/html") :=
  typed_failure_is_rejection htmlResourceParser resource hmedia hparse

end Silmaril.Markup.WebTiles
