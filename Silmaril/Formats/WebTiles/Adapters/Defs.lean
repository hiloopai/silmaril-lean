module

public import Silmaril.Formats.Parser.Defs
public import Silmaril.Formats.Dasl.Masl.Tile
public import Silmaril.Parse.Html.Defs
public import Silmaril.Semantics.WebTiles.Defs

/-!
# Web Tiles parser adapters

This module composes the relational parser interface with the MASL Bundle Mode and the bounded
HTML parser. Resource acquisition is an explicit caller-supplied CID lookup. No CAR, AT, or CID
integrity implementation is hidden behind this boundary.
-/

@[expose] public section

namespace Silmaril.Formats.WebTiles

universe u

open Silmaril.Formats.Parser
open Silmaril.Formats.Dasl.Masl

abbrev Bytes := List UInt8
abbrev Cid := Silmaril.Formats.Dasl.Masl.Cid

/-- Resource lookup is the acquisition boundary. The caller decides where bytes come from. -/
abbrev ResourceLookup := Cid → Option Bytes

/-- Metadata and source identity declared by MASL are retained beside acquired bytes. -/
structure RawResource where
  declaration : Resource
  bytes : Bytes
  mediaType : Option String

/-- A raw tile retains the original manifest bytes, the validated MASL model, and every declared
    resource with its path, CID, metadata, media type, and acquired bytes. -/
structure RawTile where
  manifestBytes : Bytes
  manifest : {model : Model // tileManifest model.value = true}
  resources : List RawResource

inductive TileParseError where
  | invalidManifest
  | missingResource (path : String)
  deriving DecidableEq, Repr

def declaredMediaType (resource : Resource) : Option String := do
  let fields ← objectEntries resource.metadata
  let value ← member fields "content-type"
  string? value

def loadResource (lookup : ResourceLookup) (resource : Resource) : Except TileParseError RawResource :=
  match lookup resource.src with
  | none => .error (.missingResource resource.path)
  | some bytes => .ok
      { declaration := resource
        bytes := bytes
        mediaType := declaredMediaType resource }

def loadResources (lookup : ResourceLookup) : List Resource → Except TileParseError (List RawResource)
  | [] => .ok []
  | resource :: rest => do
      let loaded ← loadResource lookup resource
      let tail ← loadResources lookup rest
      pure (loaded :: tail)

/-- Parse MASL bytes, require the Web Tiles Bundle Mode boundary, then acquire each declared
    resource through the caller's lookup. A lookup miss is an explicit failure. -/
def parseRawTile (lookup : ResourceLookup) (bytes : Bytes) : Except TileParseError RawTile :=
  match Silmaril.Formats.Dasl.Masl.parse? bytes with
  | none => .error .invalidManifest
  | some manifest =>
      if h : Silmaril.Formats.Dasl.Masl.tileManifest manifest.value then
        let validated := ⟨manifest, h⟩
        match loadResources lookup validated.val.resources with
        | .error error => .error error
        | .ok resources => .ok
            { manifestBytes := bytes
              manifest := validated
              resources := resources }
      else .error .invalidManifest

/-- The raw parser object preserves a parse failure as rejection. -/
def rawParserObj (lookup : ResourceLookup) : ParserObj where
  AST := RawTile
  parse := ofPartial fun bytes => (parseRawTile lookup bytes).toOption

inductive ResourceBody (Ast : Type u) where
  | raw (bytes : Bytes)
  | typed (ast : Ast)
  deriving Repr

structure TypedResourceParser (Ast : Type u) where
  mediaType : String
  parse : Bytes → Option Ast

inductive TypedResourceError where
  | mediaTypeMismatch (path : String) (expected actual : Option String)
  | parseFailed (path : String) (mediaType : String)
  deriving Repr

inductive ResourceMode (Ast : Type u) where
  | preserveRaw
  | parseTyped (parser : TypedResourceParser Ast)

/-- Typed parsing is selected explicitly. A selected parser failure is returned as an error and
    never silently converted to raw bytes. -/
def adaptResource {Ast : Type u} (mode : ResourceMode Ast) (resource : RawResource) :
    Except TypedResourceError (ResourceBody Ast) :=
  match mode with
  | .preserveRaw => .ok (.raw resource.bytes)
  | .parseTyped parser =>
      if resource.mediaType == some parser.mediaType then
        match parser.parse resource.bytes with
        | some ast => .ok (.typed ast)
        | none => .error (.parseFailed resource.declaration.path parser.mediaType)
      else .error (.mediaTypeMismatch resource.declaration.path (some parser.mediaType)
        resource.mediaType)

def htmlResourceParser : TypedResourceParser Silmaril.Parse.Html.Document :=
  { mediaType := "text/html"
    parse := Silmaril.Parse.Html.parse? }

def htmlParserObj : ParserObj where
  AST := Silmaril.Parse.Html.Document
  parse := ofPartial Silmaril.Parse.Html.parse?

end Silmaril.Formats.WebTiles
