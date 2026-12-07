module

public import Silmaril.Formats.JsonSchema.Dasl.Defs

/-!
# MASL Bundle Mode and Web Tiles manifests as DASL JSON Schemas

Sources: MASL (`masl` in `references.bib`, last updated 2026-11-20), Web Tiles (`web-tiles`,
last updated 2026-11-24), both pinned by the SHA-256 of the published HTML, and the AT Protocol
data model's `blob` type, which `Silmaril.Formats.Atproto.Blob` (#9486) implements over DRISL.

This module is the **schema-expressible layer** of MASL. It keeps three questions apart, in the
same way as the MASL processor of draft #9462 (`Silmaril.Formats.Dasl.Masl`, not imported here):

| Question | Here |
| --- | --- |
| Strict authoring: does the author meet every MASL "must" and Lexicon type? | `authoring` = schema verdict ∧ `authoringChecks` |
| Consumer semantics: what does a conforming consumer act on? | `consumerDroppedTargets` (report only) |
| Context obligations: CAR, Web Tiles, AT | `tileCar`, `tile`, `tileAt`, `tileAtJson`, `atBlobCodecOk`, `atLexiconLengthsOk` |

A schema verdict of `valid` is **not** authoring validity: `authoring` also needs
`authoringChecks`, the cross-reference rules that JSON Schema 2020-12 cannot express.

## Schema assertions

`maslDefs link src` holds the shared definitions. `link` is the schema of a link (`prev`,
`roots`, single-mode `src`); `src` is the schema of a resource entry's `src`.
* MASL "Bundle Mode": `resources` keys "are complete paths that must start with `/`"
  (`propertyNames` `pattern` `^/`); values "must have an `src` field pointing to the resource's
  CID" (`required` `src`).
* MASL single mode `src` (a link), "Versioning" `prev` (a link), "AT Compatibility" `$type`
  (`const` `ing.dasl.masl`), "CAR Compatibility" `version` (integer 1) and `roots` (links).
  The top-level `src` must be a link even in Bundle Mode, where consumers ignore it (Lexicon
  `cid-link`).
* Supported HTTP headers are strings, at the root and in resource entries (Lexicon). A root
  `sourcemap` or `speculation-rules` is an authoring error in both modes: Single Mode has no
  `resources` to name, and Bundle Mode root headers are not resource headers (`not` of
  `required`).
* MASL "App Manifest": `icons`/`screenshots` items have a string `src`, and their `type` field
  "must not be used" (`not` of `required` `type`). The lexicons give the other member types
  and `sizing` (integers with `minimum` 1, a string `fit`). `knownValues` is open-ended.
* Web Tiles "Tile Manifests": `name` and `resources`, and `resources` includes `/`.
* AT blobs (`atBlob link`): `$type` `blob`, `ref` a link, `mimeType` a non-empty string, `size` an
  integer in `[0, 2^63)`, and any other key starts with `$`, as in the AT data model and
  `Atproto.Blob.BlobRef`.

MASL says other resource-entry members "must be ignored", so no schema closes an object.

## Links: DRISL tag 42 versus AT JSON `$link`

In DRISL (what is hashed and signed), a link is CBOR tag 42, the DASL atom `cid-link`
(`cidLink`). In AT JSON, a link is the object `{"$link": "b…"}` (`jsonLink`). The two schemas
accept disjoint sets of instances (`Thms.cidLink_jsonLink_disjoint`), so a document is read as
one or the other, never both: `tile`/`tileAt` take DRISL instances, and `tileAtJson` takes AT
JSON instances. A tag-42 link inside a `$link` object (the hybrid) is accepted by neither.

## Authoring checks outside JSON Schema

`authoringChecks` (each a MASL "must"):
* `targetsResolve`: every resource's `sourcemap` and `speculation-rules`, when present, is a
  string naming *another* resource.
* `imagesResolve`: every `icons`/`screenshots` `src` names a resource.

## Consumer semantics (report only)

MASL tells consumers to ignore a `sourcemap` that does not name another resource.
`consumerDroppedTargets` lists such headers for `sourcemap` and also for `speculation-rules`
(MASL states the same rule for it without a consumer action; #9462 makes the same conservative
choice). A dropped header leaves the bundle usable for consumers, but the document is still
invalid for authoring. Other consumer rules (ignored top-level `src` in Bundle Mode, root
headers in Bundle Mode, other casing, `content-encoding`) are #9462's `effective?`, not modelled
here.

## Gaps of this layer

* **Integers versus floats.** Instances carry numbers by value (Validation §6.1.1), so the DRISL
  float `1.0` satisfies `"version": {"type": "integer", "const": 1}` although MASL wants the
  integer 1. `drislVersionInteger` checks the DRISL tree directly.
* **CID contents.** Links are opaque to schemas: the AT `raw` codec is `atBlobCodecOk`, and the
  DASL hash rules are the DRISL reader's `CidProfile`.
* AT's whole-record data model (no floats, `Int64`) is `Atproto.Blob`/`OrderedATProto`, not
  checked here. The `maxGraphemes` limits are not modelled; Lexicon `maxLength` (UTF-8 bytes) is
  `atLexiconLengthsOk`. The `$type` tension that #9462 reports (`ing.dasl.masl#masl` against
  MASL's `ing.dasl.masl`) is not resolved.
* Resource integrity (bytes against CIDs, error 428), declared sizes, the tile CID, the `link`
  header's targets, URL resolution, CSP and execution contexts are outside the manifest.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema.MaslBundle

open Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Dasl

def string : Schema := .obj [.type ["string"]]
def stringArray : Schema := .obj [.type ["array"], .items string]
def positiveInteger : Schema := .obj [.type ["integer"], .minimum 1]

/-- A DRISL link: the DASL atom `cid-link` (CBOR tag 42). -/
def cidLink : Schema := .obj [.type ["cid-link"]]

/-- An AT JSON link: exactly `{"$link": <string>}`. -/
def jsonLink : Schema :=
  .obj [.type ["object"], .required ["$link"], .properties [("$link", string)],
    .additionalProperties (.bool false)]

/-- The HTTP headers MASL supports ("HTTP Headers"); the lexicons give each a string value. -/
def httpHeaders : List String :=
  ["content-disposition", "content-language", "content-security-policy", "content-type", "link",
    "permissions-policy", "referrer-policy", "service-worker-allowed", "sourcemap",
    "speculation-rules", "supports-loading-mode", "x-content-type-options"]

/-- Headers whose value must name another resource. -/
def targetHeaders : List String := ["sourcemap", "speculation-rules"]

/-- An `icons` or `screenshots` item: a string `src`, and no `type`. -/
def image (extra : List String) : Schema :=
  .obj [.type ["object"], .required ["src"],
    .properties (("src", string) :: extra.map (·, string)), .not (.obj [.required ["type"]])]

/-- An AT `blob` with links read by `link`. -/
def atBlob (link : Schema) : Schema :=
  .obj [.type ["object"], .required ["$type", "ref", "mimeType", "size"],
    .properties [("$type", .obj [.const (.string "blob")]), ("ref", link),
      ("mimeType", .obj [.type ["string"], .minLength 1]),
      ("size", .obj [.type ["integer"], .minimum 0, .maximum (2 ^ 63 - 1)])],
    .propertyNames (.obj [.anyOf [.obj [.enum [.string "$type", .string "ref", .string "mimeType",
      .string "size"]], .obj [.pattern "^\\$"]]])]

/-- Definitions shared by every variant. `link` reads `prev`, `roots` and single-mode `src`;
`src` reads a resource entry's `src`. -/
def maslDefs (link src : Schema) : List (String × Schema) :=
  [("resource", .obj [.type ["object"], .required ["src"],
      .properties (("src", src) :: httpHeaders.map (·, string))]),
   ("resources", .obj [.type ["object"], .propertyNames (.obj [.pattern "^/"]),
      .additionalProperties (.ref "resource")]),
   ("masl", .obj [.type ["object"],
      .not (.obj [.anyOf (targetHeaders.map fun h => .obj [.required [h]])]),
      .properties ([
      ("src", link), ("resources", .ref "resources"), ("prev", link),
      ("$type", .obj [.const (.string "ing.dasl.masl")]),
      ("version", .obj [.type ["integer"], .const (.number 1)]),
      ("roots", .obj [.type ["array"], .items link]),
      ("name", string), ("short_name", string), ("description", string),
      ("background_color", string), ("theme_color", string), ("categories", stringArray),
      ("icons", .obj [.type ["array"], .items (image ["sizes", "purpose"])]),
      ("screenshots", .obj [.type ["array"], .items (image ["sizes", "label"])]),
      ("sizing", .obj [.type ["object"], .properties [
        ("width", positiveInteger), ("height", positiveInteger),
        ("minWidth", positiveInteger), ("minHeight", positiveInteger),
        ("maxWidth", positiveInteger), ("maxHeight", positiveInteger), ("fit", string)]])] ++
      httpHeaders.map (·, string))])]

/-- A MASL document in Bundle Mode, with DRISL links. -/
def bundle : Document := ⟨maslDefs cidLink cidLink, .obj [.ref "masl", .required ["resources"]]⟩

def tileRoot : Schema :=
  .obj [.ref "masl", .required ["name", "resources"],
    .properties [("resources", .obj [.required ["/"]])]]

/-- A Web Tiles manifest with DRISL links. -/
def tile : Document := ⟨maslDefs cidLink cidLink, tileRoot⟩

/-- A Web Tiles manifest as a CAR header: CAR's `version` and `roots` are required. -/
def tileCar : Document :=
  ⟨maslDefs cidLink cidLink, .obj [.allOf [tileRoot], .required ["version", "roots"]]⟩

/-- A Web Tiles manifest in an AT record, as DRISL: resources point to blobs, links are tag 42. -/
def tileAt : Document := ⟨maslDefs cidLink (atBlob cidLink), tileRoot⟩

/-- A Web Tiles manifest in an AT record, as AT JSON: every link is `{"$link": …}`. -/
def tileAtJson : Document := ⟨maslDefs jsonLink (atBlob jsonLink), tileRoot⟩

/-- Patterns used above: `^/` and `^\$`. `prefixRegex` decides both exactly. -/
abbrev dialect (Link : Type) : Dialect (Atom Link) := Dasl.dialect prefixRegex

section Checks
variable {Link : Type}

def member? (v : Value Link) (k : String) : Option (Value Link) :=
  match v with
  | .object ms => Inst.lookup ms k
  | _ => none

/-- The names of the `resources` map. -/
def resourcePaths (v : Value Link) : List String :=
  match member? v "resources" with
  | some (.object ms) => ms.map (·.1)
  | _ => []

/-- Every `icons` and `screenshots` `src` names a resource (MASL "App Manifest"). -/
def imagesResolve (v : Value Link) : Bool :=
  ["icons", "screenshots"].all fun field =>
    match member? v field with
    | some (.array items) => items.all fun item =>
        match member? item "src" with
        | some (.string path) => (resourcePaths v).contains path
        | _ => true
    | _ => true

/-- `(resource, header)` pairs where a target header is present but is not a string naming
another resource. -/
def badTargets (v : Value Link) : List (String × String) :=
  match member? v "resources" with
  | some (.object ms) => ms.flatMap fun m => targetHeaders.filterMap fun h =>
      match member? m.2 h with
      | none => none
      | some (.string target) =>
        if target != m.1 && (ms.map (·.1)).contains target then none else some (m.1, h)
      | some _ => some (m.1, h)
  | _ => []

/-- Authoring: every `sourcemap` / `speculation-rules` names another resource. -/
def targetsResolve (v : Value Link) : Bool := (badTargets v).isEmpty

/-- The MASL "must"s that JSON Schema 2020-12 cannot express. -/
def authoringChecks (v : Value Link) : Bool := targetsResolve v && imagesResolve v

/-- Strict authoring: the schema verdict and the authoring checks. `none` if the schema verdict is
undecided. -/
def authoring [DecidableEq Link] (doc : Document) (fuel : Nat) (v : Value Link) : Option Bool :=
  (validate (dialect Link) doc fuel v).map (· && authoringChecks v)

/-- Consumer semantics (report only): the target headers a consumer drops. -/
def consumerDroppedTargets (v : Value Link) : List (String × String) := badTargets v

/-- AT: every blob `ref` in `resources` has the `raw` codec, given a reader of link codecs. -/
def atBlobCodecOk (codec : Link → Option UInt8) (v : Value Link) : Bool :=
  match member? v "resources" with
  | some (.object ms) => ms.all fun m =>
      match (member? m.2 "src").bind (member? · "ref") with
      | some (.leaf (.link cid)) => codec cid == some 0x55
      | _ => true
  | _ => true

/-- The Web Tiles lexicon's `maxLength` limits on AT, in UTF-8 bytes as Lexicon counts them. -/
def atLexiconLengthsOk (v : Value Link) : Bool :=
  [("name", 1000), ("description", 3000)].all fun (field, limit) =>
    match member? v field with
    | some (.string s) => decide (s.utf8ByteSize ≤ limit)
    | _ => true

end Checks

/-- The codec byte of a binary CIDv1 (`01 codec …`). -/
def cidCodec {profile : Cbor.Drisl.CidProfile} (cid : Cbor.Drisl.Cid profile) : Option UInt8 :=
  match cid.val with
  | 0x01 :: codec :: _ => some codec
  | _ => none

/-- On the DRISL tree: a top-level `version`, if present, is a CBOR integer (not a float). -/
def drislVersionInteger {L : Type} : Cbor.Drisl.Ordered L → Bool
  | .map entries => go entries
  | _ => true
where
  go : RawSyn String (Cbor.Drisl.Scalar Cbor.Drisl.Number L) .obj → Bool
    | .objCons "version" (.scalar (.data (.number (.float _)))) _ => false
    | .objCons _ _ tail => go tail
    | .objNil => true

end Silmaril.Formats.JsonSchema.MaslBundle
