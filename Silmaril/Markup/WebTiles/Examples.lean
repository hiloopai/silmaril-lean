module

import Silmaril.Markup.WebTiles.Thms
import Silmaril.Formats.WebTiles.Adapters.Examples
meta import Silmaril.Markup.WebTiles.Defs
meta import Silmaril.Formats.WebTiles.Adapters.Examples

/-! # HTML Web Tiles examples

These are the typed HTML checks that used to be in
`Silmaril.Formats.WebTiles.Adapters.Examples`, unchanged, over that module's
fixture resource. -/

namespace Silmaril.Markup.WebTiles

open Silmaril.Formats.WebTiles

#guard (adaptResource (.parseTyped htmlResourceParser) fixtureRawResource).isOk
#guard (adaptResource (.preserveRaw : ResourceMode Silmaril.Parse.Html.Document)
    fixtureRawResource).isOk

#guard match adaptResource (.parseTyped htmlResourceParser) malformedHtmlResource with
  | .error _ => true
  | .ok _ => false

end Silmaril.Markup.WebTiles
