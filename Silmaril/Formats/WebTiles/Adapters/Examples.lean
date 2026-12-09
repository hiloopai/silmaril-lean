module

public import Silmaril.Formats.WebTiles.Adapters.Defs
public import Silmaril.Formats.Dasl.Masl.Defs
import Silmaril.Formats.WebTiles.Adapters.Thms
import Silmaril.Formats.Parser.Tile.Defs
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

#guard (adaptResource (.preserveRaw : ResourceMode Unit) fixtureRawResource).isOk

def malformedHtmlResource : RawResource :=
  { fixtureRawResource with bytes := "<main>".toUTF8.data.toList }

-- The typed HTML checks over these fixtures are in `Silmaril.Markup.WebTiles.Examples`.


def producerFixtureBytes : Bytes := fixtureBytes

def producerFixtureResolver : Silmaril.Formats.Parser.Tile.Resolver Cid := fixtureLookup

#guard match parseMasl producerFixtureBytes with
  | .ok tile => tile.manifestBytes == producerFixtureBytes &&
      tile.input.declared.map Silmaril.Formats.Parser.Tile.Declared.path == ["/"]
  | .error _ => false

#guard match parseMasl producerFixtureBytes with
  | .ok tile => (Silmaril.Formats.Parser.Tile.assemble? Silmaril.Formats.Parser.Tile.rawExec
      producerFixtureResolver tile.input).isOk
  | .error _ => false

def producerFixtureDeclared : Silmaril.Formats.Parser.Tile.Declared Cid :=
  { path := "/"
    ref := fixtureCid
    mediaType := some "text/html"
    metadata := [("content-type", "text/html")] }

-- Projected metadata keeps only string-valued entries: `content-type`, not the `src` CID link.
#guard match parseMasl producerFixtureBytes with
  | .ok tile => tile.input.name == "adapter fixture" &&
      tile.input.declared == [producerFixtureDeclared]
  | .error _ => false

-- The complete MASL metadata, including the `src` link, is retained on the declaration.
#guard match parseMasl producerFixtureBytes with
  | .ok tile => tile.declarations.map (fun d => (objectEntries d.metadata).map (·.map (·.1))) ==
      [some ["src", "content-type"]]
  | .error _ => false

-- A resolver miss is reported by the generic assembly as missing data, not by `parseMasl`.
#guard match parseMasl producerFixtureBytes with
  | .ok tile =>
      match Silmaril.Formats.Parser.Tile.assemble? Silmaril.Formats.Parser.Tile.rawExec
          (maslResolve fun _ => none) tile.input with
      | .error (.missingData "/") => true
      | _ => false
  | .error _ => false

#guard !(parseMasl []).isOk

end Silmaril.Formats.WebTiles
