module

public import Silmaril.Formats.Dasl.Masl.Tile
public import Silmaril.Formats.Parser.Tile.Defs

/-!
# MASL Web Tiles producer

This module is the format-specific producer for the generic Web Tiles assembly seam. It parses
MASL bytes, retains the original bytes and the validated manifest, and exposes declaration metadata
through a `TileInput Cid`. Resource bytes are acquired later through the shared `Tile.Resolver`
interface. No typed resource parser, raw fallback policy, CAR reader, AT verifier, or transport
claim is defined here.
-/

@[expose] public section

namespace Silmaril.Formats.WebTiles

open Silmaril.Formats.Dasl.Masl
open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.Tile

abbrev Bytes := List UInt8
abbrev Cid := Silmaril.Formats.Dasl.Masl.Cid
abbrev Resolver := Tile.Resolver Cid

/-- The declared media type, when MASL metadata has a string `content-type` member. -/
def declaredMediaType (resource : Resource) : Option String := do
  let fields ← objectEntries resource.metadata
  let value ← member fields "content-type"
  string? value

/-- String-valued declaration metadata copied into the shared input. The complete MASL metadata
    value remains in `MaslDeclaration.metadata`. -/
def stringMetadata (value : Value) : List (String × String) :=
  match objectEntries value with
  | none => []
  | some entries => entries.filterMap fun entry =>
      (string? entry.2).map fun text => (entry.1, text)

/-- One MASL resource declaration with its path, CID, complete metadata and media type retained. -/
structure MaslDeclaration where
  path : String
  cid : Cid
  metadata : Value
  mediaType : Option String

/-- The format-specific result handed to generic tile assembly. The subtype carries the validated
    Web Tiles root invariant, while `input` is the shared `TileInput Cid` boundary. -/
structure MaslTile where
  manifestBytes : Bytes
  manifest : {model : Model // tileManifest model.value = true}
  declarations : List MaslDeclaration
  input : TileInput Cid

inductive MaslParseError where
  | invalidManifest
  deriving DecidableEq, Repr

def declarationOf (resource : Resource) : MaslDeclaration :=
  { path := resource.path
    cid := resource.src
    metadata := resource.metadata
    mediaType := declaredMediaType resource }

def inputDeclarationOf (declaration : MaslDeclaration) : Declared Cid :=
  { path := declaration.path
    ref := declaration.cid
    mediaType := declaration.mediaType
    metadata := stringMetadata declaration.metadata }

def inputOf (name : String) (declarations : List MaslDeclaration) : TileInput Cid :=
  { name := name
    declared := declarations.map inputDeclarationOf }

/-- Parse a MASL Web Tiles manifest and produce the generic bytes-side input. -/
def parseMasl (bytes : Bytes) : Except MaslParseError MaslTile :=
  match Silmaril.Formats.Dasl.Masl.parse? bytes with
  | none => .error .invalidManifest
  | some model =>
      if h : tileManifest model.value then
        let manifest := ⟨model, h⟩
        match objectEntries model.value with
        | none => .error .invalidManifest
        | some entries =>
            match (member entries "name").bind string? with
            | none => .error .invalidManifest
            | some name =>
                let declarations := model.resources.map declarationOf
                .ok
                  { manifestBytes := bytes
                    manifest := manifest
                    declarations := declarations
                    input := inputOf name declarations }
      else .error .invalidManifest

/-- The producer's output uses the shared resolver boundary. -/
def resolve (lookup : Cid → Option Bytes) : Resolver := lookup

end Silmaril.Formats.WebTiles
