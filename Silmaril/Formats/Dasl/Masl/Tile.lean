module

public import Silmaril.Formats.Dasl.Masl.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.Masl

open Silmaril.Formats
open Silmaril.Formats.Cbor.Drisl

/-! The Web Tiles boundary from https://dasl.ing/tiles.html (2026-11-24).

A tile manifest is a MASL document in Bundle Mode with a `name` and a
`resources` map that has a `/` entry. Browser execution, origin set-up, the
`sizing` protocol and URL resolution are not modelled.

**AT blob sources.** On AT, a resource `src` is an AT `blob` object, not a
`cid-link` (Web Tiles, "Appendix: Tiles Lexicon"; AT data model, "blob Type",
https://atproto.com/specs/data-model). Its `ref` is a link with codec `raw`.
The link has two representations, which are not interchangeable:

* DRISL / DAG-CBOR (the signed, hashed record): `ref` is the CBOR tag-42 link
  itself (`atBlobCbor?`);
* AT JSON (HTTP APIs, and the spec's examples): `ref` is the wrapper object
  `{ "$link": "b…" }` holding a base32 CID string (`atBlobJson?`).

A tag-42 link wrapped in a `$link` map is neither, and both readers reject it.

**Declared size vs verified acquisition.** `size` and `mimeType` are claims
made for the PDS. A context must check each resource's bytes against its CID
before use and fail the load with code 428 (Web Tiles, "Integrity"); a matching
`size` is never evidence of integrity. `verifiedAcquisition` states that check,
with the CID construction (hashing) supplied by the caller. -/

/-! ## Tile manifests -/

def hasStringMember (entries : List (String × Value)) (name : String) : Bool :=
  (member entries name).bind string? |>.isSome

def hasRootResource (resources : List Resource) : Bool :=
  resources.any (fun resource => resource.path == "/")

def tileFieldsWith (profile : Profile) (entries : List (String × Value)) :
    Option (List Resource) := do
  let name ← member entries "name"
  let _ ← string? name
  let resources ← member entries "resources"
  resourceEntriesWith profile resources

def tileFields : List (String × Value) → Option (List Resource) := tileFieldsWith drisl

/-- Strict authoring: MASL authoring validity under `profile`, plus a string
`name` and a `/` resource. -/
def tileManifestWith (profile : Profile) (value : Value) : Bool :=
  match objectEntries value with
  | none => false
  | some entries =>
      match tileFieldsWith profile entries with
      | some resources => validateWith profile value && hasRootResource resources
      | none => false

def tileManifest : Value → Bool := tileManifestWith drisl

/-- Consumer reading of a tile: the effective Bundle Mode model with a string
`name` and a `/` resource. Ineffective headers are dropped, not fatal. -/
def tileWith? (profile : Profile) (value : Value) : Option Effective := do
  let entries ← objectEntries value
  if !hasStringMember entries "name" then none else
    let model ← effectiveWith profile value
    if model.mode == .bundle && model.resources.any (·.path == "/") then some model else none

def tile? : Value → Option Effective := tileWith? drisl

/-- Headers served for a tile resource. The execution context drops
`speculation-rules`; filtering `link` to in-tile targets needs a `Link`
header parser and is not modelled. -/
def tileHeaders (resource : EffectiveResource) : List Header :=
  resource.headers.filter (·.1 != "speculation-rules")

/-! ## AT blob references -/

/-- An AT blob reference. `size` and `mimeType` are declared, not verified. -/
structure AtBlob where
  ref : Cid
  mimeType : String
  size : Nat
  deriving DecidableEq

/-- The four protocol fields of an AT `blob` node. -/
def atBlobFields : List String := ["$type", "ref", "mimeType", "size"]

/-- The fields shared by both representations; `ref` is read by `refOf`. As in
the AT data model, other keys must start with `$` (unknown `$` fields are
ignored), and `size` is a non-negative signed 64-bit integer. -/
def atBlobWith (refOf : Value → Option Cid) (value : Value) : Option AtBlob := do
  let entries ← objectEntries value
  let ref ← (member entries "ref").bind refOf
  if (member entries "$type").bind string? != some "blob" then none else
  if !entries.all (fun entry =>
      atBlobFields.contains entry.1 || "$".toList.isPrefixOf entry.1.toList) then none else
    let mimeType ← (member entries "mimeType").bind string?
    if mimeType.isEmpty then none else
      let size ← (member entries "size").bind natural?
      if size < 2 ^ 63 then pure ⟨ref, mimeType, size⟩ else none

/-- DRISL / DAG-CBOR blob: `ref` is a tag-42 link. -/
def atBlobCbor? : Value → Option AtBlob := atBlobWith link?

/-- AT JSON blob: `ref` is `{ "$link": "b…" }`. -/
def atBlobJson? : Value → Option AtBlob := atBlobWith jsonLink?

/-- The CID's codec is `raw` (0x55), as AT requires for blob links. Codes
below 128 are one-byte varints, so the second byte decides it. -/
def rawCodec (cid : Cid) : Bool := cid.val[1]? == some 0x55

def AtBlob.strict (blob : AtBlob) : Bool := rawCodec blob.ref

def atBlobSrc (read : Value → Option AtBlob) (value : Value) : Option Cid :=
  match read value with
  | some blob => if blob.strict then some blob.ref else none
  | none => none

/-- Tile manifests inside AT records, in DRISL form (tag-42 `prev`/`roots`,
blob `src`). -/
def atCbor : Profile := ⟨link?, atBlobSrc atBlobCbor?⟩

/-- Tile manifests in AT JSON (`$link` wrappers everywhere). -/
def atJson : Profile := ⟨jsonLink?, atBlobSrc atBlobJson?⟩

/-- Compatibility: is the value a DRISL-form AT blob? -/
def atBlob (value : Value) : Bool := (atBlobCbor? value).isSome

/-- Compatibility: the tag-42 `ref` of a DRISL-form AT blob. -/
def cidRef? (value : Value) : Option Cid := (atBlobCbor? value).map AtBlob.ref

def atResourceEntry (entry : String × Value) : Bool :=
  match objectEntries entry.2 with
  | none => false
  | some fields => ((member fields "src").bind (atBlobSrc atBlobCbor?)).isSome

/-- Strict authoring of a DRISL-form AT tile manifest. -/
def atTileManifest : Value → Bool := tileManifestWith atCbor

/-- Strict authoring of an AT JSON tile manifest. -/
def atTileManifestJson : Value → Bool := tileManifestWith atJson

/-- The declared blob of every resource, for upload and verification. -/
def atResources? (read : Value → Option AtBlob) (value : Value) :
    Option (List (String × AtBlob)) := do
  let entries ← objectEntries value
  let resources ← (member entries "resources").bind objectEntries
  resources.mapM fun entry => do
    let fields ← objectEntries entry.2
    pure (entry.1, ← (member fields "src").bind read)

/-! ## Acquisition -/

/-- Verified acquisition: the bytes' CID, computed by `cidOf`, is the declared
one. This is the Web Tiles integrity check; failing it fails the load (428). -/
def verifiedAcquisition (cidOf : List UInt8 → Cid) (src : Cid) (bytes : List UInt8) : Bool :=
  decide (cidOf bytes = src)

/-- The declared size agrees with the bytes. Necessary for a PDS, never
sufficient for integrity. -/
def sizeMatches (blob : AtBlob) (bytes : List UInt8) : Bool := bytes.length == blob.size

/-- The publisher check before using an `uploadBlob` reference: CID and size
are those of the uploaded bytes. -/
def verifiedUpload (cidOf : List UInt8 → Cid) (blob : AtBlob) (bytes : List UInt8) : Bool :=
  verifiedAcquisition cidOf blob.ref bytes && sizeMatches blob bytes

end Silmaril.Formats.Dasl.Masl
