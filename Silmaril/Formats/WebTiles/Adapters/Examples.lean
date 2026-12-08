module

public import Silmaril.Formats.WebTiles.Adapters.Thms
public import Silmaril.Formats.Dasl.Masl.Defs
meta import Silmaril.Formats.WebTiles.Adapters.Defs

/-! # Byte-level MASL producer examples

The fixture renders canonical MASL bytes, parses them through the producer, and sends its shared
`TileInput Cid` to the generic raw assembly path. Its CID is only a syntactic fixture.
-/

@[expose] public section

namespace Silmaril.Formats.WebTiles

open Silmaril.Formats.Dasl.Masl
open Silmaril.Formats.Parser.Tile

def fixtureCid : Cid := ⟨[1, 0, 0, 0], by decide⟩

def fixtureResourceMetadata : Value :=
  .map (.objCons "src" (.scalar (.link fixtureCid))
    (.objCons "content-type" (.scalar (.data (.string "application/octet-stream"))) .objNil))

def fixtureManifest : Value :=
  .map (.objCons "name" (.scalar (.data (.string "producer fixture")))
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

def fixturePayload : Bytes := [0x01, 0x02, 0x03]

def fixtureResolver : Resolver := fun cid =>
  if cid == fixtureCid then some fixturePayload else none

#guard (parseMasl fixtureBytes).isOk
#guard match parseMasl fixtureBytes with
  | .ok tile => tile.manifestBytes == fixtureBytes && tile.input.name == "producer fixture"
  | .error _ => false
#guard match parseMasl fixtureBytes with
  | .ok tile => tile.input.declared.map Declared.path == ["/"]
  | .error _ => false
#guard match parseMasl fixtureBytes with
  | .ok tile => (assemble? rawExec fixtureResolver tile.input).isOk
  | .error _ => false
#guard match parseMasl fixtureBytes with
  | .ok tile => tile.declarations[0]?.map (·.mediaType) == some (some "application/octet-stream")
  | .error _ => false

end Silmaril.Formats.WebTiles
