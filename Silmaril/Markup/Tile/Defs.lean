module

public import Silmaril.Formats.Parser.Tile.Defs
public import Silmaril.Formats.WebTiles.Adapters.Defs
public import Silmaril.Markup.Html.Defs
public import Silmaril.Markup.WebTiles.Defs

/-!
# HTML resources through the generic tile assembly seam

This module connects three existing pieces and defines no new parser:

* the MASL producer `Silmaril.Formats.WebTiles.parseRawTile`, which parses manifest bytes,
  requires the Web Tiles Bundle Mode predicate, and acquires every declared resource through the
  caller's `ResourceLookup`;
* the bounded HTML parser object `Silmaril.Markup.Html.htmlParserObj`;
* the generic typed/raw seam `Silmaril.Formats.Parser.Tile` (`ExecProfile`, `assembleWith?`).

`htmlExec` is a one-kind profile. A resource is classified as HTML exactly when its declared media
type is `htmlResourceParser.mediaType` (`text/html`), the same rule as `adaptResource`; every other
resource is unclassified and stays raw. Its parser object is `htmlParserObj`
(`htmlExec_obj`).

`inputOf` turns a raw tile into a `Tile.TileInput` whose acquisition key is the producer's
own `RawResource`. The declaration therefore keeps the MASL path, CID, full metadata value, media
type and acquired bytes, and `resolveRaw` reads the bytes the producer already acquired.
`load?` runs the whole pipeline from manifest bytes. Nothing here checks that acquired bytes match
their CID: the lookup stays the caller's acquisition boundary, as in `parseRawTile`.
-/

@[expose] public section

namespace Silmaril.Markup.Tile

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.Tile
open Silmaril.Formats.WebTiles

/-- The single resource kind of the HTML tile profile. -/
inductive Kind where
  | html
  deriving DecidableEq, Repr

/-- Classify by declared media type only, as `adaptResource` does with `htmlResourceParser`. -/
def classify (mediaType : Option String) (_path : String) : Option Kind :=
  if mediaType == some Silmaril.Markup.WebTiles.htmlResourceParser.mediaType then some .html else none

/-- HTML resources are typed by the bounded HTML parser; all other resources stay raw. -/
def htmlExec : ExecProfile where
  Kind := Kind
  Ast _ := Silmaril.Parse.Html.Document
  parse _ := Silmaril.Parse.Html.parse?
  classify := classify

/-- The relational profile of `htmlExec` uses the HTML parser object of `Markup.Html`. -/
theorem htmlExec_obj (k : Kind) : htmlExec.toProfile.obj k = Silmaril.Markup.Html.htmlParserObj :=
  rfl

/-- The manifest `name` string (a validated tile manifest always has one). -/
def manifestName (raw : RawTile) : String :=
  ((Silmaril.Formats.Dasl.Masl.objectEntries raw.manifest.val.value).bind (fun entries =>
    (Silmaril.Formats.Dasl.Masl.member entries "name").bind
      Silmaril.Formats.Dasl.Masl.string?)).getD ""

/-- A producer resource as a tile declaration. The key is the whole `RawResource`, so the MASL
    declaration (path, CID, metadata value), media type and bytes stay attached. -/
def declare (resource : RawResource) : Declared RawResource :=
  { path := resource.declaration.path
    ref := resource
    mediaType := resource.mediaType }

/-- The assembly input of a raw tile, in manifest order. -/
def inputOf (raw : RawTile) : TileInput RawResource :=
  { name := manifestName raw
    declared := raw.resources.map declare }

/-- Resolve a declaration to the bytes the producer already acquired. -/
def resolveRaw : Resolver RawResource := fun resource => some resource.bytes

/-- A loaded tile: the producer's raw tile and the assembled typed tile. -/
structure Loaded where
  raw : RawTile
  tile : Manifest htmlExec.toProfile

/-- Errors of the end-to-end pipeline: manifest or acquisition, then assembly. -/
inductive LoadError where
  | producer (error : TileParseError)
  | assembly (error : AssemblyError)
  deriving DecidableEq, Repr

/-- Parse manifest bytes, acquire resources through `lookup`, then assemble in `mode`. -/
def load? (mode : Mode) (lookup : ResourceLookup) (bytes : Bytes) : Except LoadError Loaded :=
  match parseRawTile lookup bytes with
  | .error e => .error (.producer e)
  | .ok raw =>
      match assembleWith? htmlExec mode resolveRaw (inputOf raw) with
      | .error e => .error (.assembly e)
      | .ok tile => .ok ⟨raw, tile⟩

/-- Every declaration (with its producer resource) beside its assembled resource. -/
def Loaded.annotated (loaded : Loaded) :
    List (Declared RawResource × Silmaril.Semantics.WebTiles.SubresourceAst
      (Typed htmlExec.toProfile)) :=
  annotate (inputOf loaded.raw) loaded.tile

end Silmaril.Markup.Tile
