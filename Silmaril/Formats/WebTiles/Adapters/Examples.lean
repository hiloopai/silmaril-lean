module

public import Silmaril.Formats.WebTiles.Adapters.Defs
public import Silmaril.Formats.Dasl.Masl.Defs
import Silmaril.Formats.WebTiles.Adapters.Thms
meta import Silmaril.Formats.WebTiles.Adapters.Defs

/-! # Byte-level Web Tiles adapter examples

The fixture uses canonical MASL bytes produced by the MASL renderer, then feeds those bytes back
through the raw tile parser and a caller-provided lookup. Its CID is only a syntactic fixture. -/

@[expose] public section

namespace Silmaril.Formats.WebTiles

open Silmaril.Formats.Dasl.Masl

def fixtureCid : Cid := ⟨[1, 0, 0, 0], by decide⟩

def fixtureResourceMetadata : Value :=
  .map (.objCons "src" (.scalar (.link fixtureCid))
    (.objCons "content-type" (.scalar (.data (.string "text/html"))) .objNil))

def fixtureManifest : Value :=
  .map (.objCons "name" (.scalar (.data (.string "adapter fixture")))
    (.objCons "resources"
      (.map (.objCons "/" fixtureResourceMetadata .objNil)) .objNil))

def fixtureModel : Model :=
  { value := fixtureManifest
    mode := .bundle
    rawSrc := none
    src := none
    resources := [{ path := "/", src := fixtureCid, metadata := fixtureResourceMetadata }] }

def fixtureBytes : Bytes :=
  (Silmaril.Formats.Dasl.Masl.render? fixtureModel).getD []

def fixtureHtml : Bytes := "<main><p>fixture</p></main>".toUTF8.data.toList

def fixtureLookup : ResourceLookup := fun cid =>
  if cid == fixtureCid then some fixtureHtml else none

#guard (Silmaril.Formats.Dasl.Masl.parse? fixtureBytes).isSome
#guard (parseRawTile fixtureLookup fixtureBytes).isOk

def fixtureRawResource : RawResource :=
  { declaration :=
      { path := "/"
        src := fixtureCid
        metadata := fixtureResourceMetadata }
    bytes := fixtureHtml
    mediaType := some "text/html" }

#guard (adaptResource (.parseTyped htmlResourceParser) fixtureRawResource).isOk
#guard (adaptResource (.preserveRaw : ResourceMode Silmaril.Parse.Html.Document)
    fixtureRawResource).isOk

def malformedHtmlResource : RawResource :=
  { fixtureRawResource with bytes := "<main>".toUTF8.data.toList }

#guard match adaptResource (.parseTyped htmlResourceParser) malformedHtmlResource with
  | .error _ => true
  | .ok _ => false

end Silmaril.Formats.WebTiles
