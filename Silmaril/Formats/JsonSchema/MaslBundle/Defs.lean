module

public import Silmaril.Formats.JsonSchema.Dasl.Defs

/-!
# MASL Bundle Mode and Web Tiles manifests as DASL JSON Schemas

Sources: MASL (`masl` in `references.bib`, last updated 2026-11-20) and Web Tiles (`web-tiles`,
last updated 2026-11-24). Both are pinned by the SHA-256 of the published HTML. Both documents
are *Stabilising*. Each constraint below is either a **schema assertion** (in a `Document`) or an
**extra check** (a function on instances), and names its source sentence. Everything else is
listed under the gaps.

## Schema assertions

`maslDefs src` holds the shared definitions; `src` is the schema of a resource entry's `src`:
`cid-link` natively, the AT blob object on AT.
* MASL "Bundle Mode": `resources` keys "are complete paths that must start with `/`"
  (`propertyNames` `pattern` `^/`). Values "must have an `src` field pointing to the resource's
  CID" (`required` `src`, `src` a `cid-link`).
* MASL "single mode": a top-level `src` is a tag-42 CID (`cid-link`).
* MASL "Versioning": `prev`, "if present, must be a tag 42 CID".
* MASL "AT Compatibility": `$type`, "if present, must be a string and must be set to the value
  `ing.dasl.masl`" (`const`).
* MASL "CAR Compatibility": `version` "set to integer 1" (`const 1`) and `roots` "an array (that
  may be empty) of tag 42 CIDs". `tileCar` requires both, as Web Tiles "Tiles in CAR" does.
* The MASL and Web Tiles lexicons give the types of the HTTP headers and Web App Manifest
  members (`string`, arrays of strings, `icons`/`screenshots` items with a required string
  `src`) and of `sizing` (integers with `minimum` 1, a string `fit`). `knownValues` in Lexicon
  is open-ended, so it is not an `enum`.
* Web Tiles "Tile Manifests": the manifest "must have a `name` and a `resources` entry, and
  `resources` must include a `/` entry" (`required` at both levels).
* Web Tiles "Appendix: Tiles Lexicon": on AT a resource's `src` is a blob. "The `$type` is
  required" (`const` `blob`), `ref` links the CID (a `cid-link`), and "the `size` is required"
  (a non-negative integer). `mimeType` is a string when present. The appendix says it "is
  required by at least some PDS versions", which is a deployment constraint, not a requirement
  of the specification, so `atBlob` does not require it.

MASL says other resource-entry members "must be ignored" and authors may add namespaced members,
so no schema here sets `additionalProperties` to `false`.

## Extra checks (not expressible in JSON Schema 2020-12)

* `imagesResolve`: MASL "App Manifest": each `icons`/`screenshots` `src` "must be a path that
  matches an entry in the `resources` map". JSON Schema cannot compare one value with another
  instance's member names.
* `ignoredSourcemaps`: MASL "HTTP Headers": `sourcemap` "must point to another resource in the
  resources map. Implementations must verify that this is the case and must ignore the header
  otherwise". A dangling `sourcemap` is therefore ignored, not an error.
* `speculationRulesResolve`: `speculation-rules` "must point to another resource in the resources
  map", with no ignore clause, so a dangling value violates MASL. (Web Tiles then drops the
  header in execution contexts.)
* `lexiconLengthsOk`: the Web Tiles lexicon's `maxLength` for `name` (1000) and `description`
  (3000). Lexicon counts UTF-8 bytes, JSON Schema `maxLength` counts code points, so this is a
  separate check on `String.utf8ByteSize`.

## Gaps

`maxGraphemes` (Unicode grapheme clusters) is not modelled. Resource integrity (Web Tiles
"Integrity": each resource's bytes against its CID, error 428), the correctness of an AT blob's
`size`, and the tile CID are properties of fetched bytes, not of the manifest. Processing rules
(`src` ignored when `resources` is present, lower-case header names only, `content-encoding`
ignored, the `/` default entry, query strings) and every CSP and execution-context requirement are
outside schema validation. DRISL-level requirements (deterministic encoding, unique keys, CID
syntax) are enforced by the DRISL reader (`validateDrislBytes`), not by these schemas.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema.MaslBundle

open Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Dasl

def string : Schema := .obj [.type ["string"]]
def cidLink : Schema := .obj [.type ["cid-link"]]
def stringArray : Schema := .obj [.type ["array"], .items string]
def positiveInteger : Schema := .obj [.type ["integer"], .minimum 1]

/-- The HTTP headers MASL supports ("HTTP Headers"); the lexicons give each a string value. -/
def httpHeaders : List String :=
  ["content-disposition", "content-language", "content-security-policy", "content-type", "link",
    "permissions-policy", "referrer-policy", "service-worker-allowed", "sourcemap",
    "speculation-rules", "supports-loading-mode", "x-content-type-options"]

/-- An `icons` or `screenshots` item: an object with a required string `src`. -/
def image (extra : List String) : Schema :=
  .obj [.type ["object"], .required ["src"], .properties (("src", string) :: extra.map (·, string))]

/-- The AT blob reference that replaces a CID `src` on AT (Web Tiles lexicon appendix). -/
def atBlob : Schema :=
  .obj [.type ["object"], .required ["$type", "ref", "size"],
    .properties [("$type", .obj [.const (.string "blob")]), ("ref", cidLink),
      ("size", .obj [.type ["integer"], .minimum 0]), ("mimeType", string)]]

/-- Definitions shared by every variant. `src` is the schema of a resource's `src`. -/
def maslDefs (src : Schema) : List (String × Schema) :=
  [("resource", .obj [.type ["object"], .required ["src"],
      .properties (("src", src) :: httpHeaders.map (·, string))]),
   ("resources", .obj [.type ["object"], .propertyNames (.obj [.pattern "^/"]),
      .additionalProperties (.ref "resource")]),
   ("masl", .obj [.type ["object"], .properties [
      ("src", cidLink), ("resources", .ref "resources"), ("prev", cidLink),
      ("$type", .obj [.const (.string "ing.dasl.masl")]),
      ("version", .obj [.type ["integer"], .const (.number 1)]),
      ("roots", .obj [.type ["array"], .items cidLink]),
      ("name", string), ("short_name", string), ("description", string),
      ("background_color", string), ("theme_color", string), ("categories", stringArray),
      ("icons", .obj [.type ["array"], .items (image ["sizes", "purpose"])]),
      ("screenshots", .obj [.type ["array"], .items (image ["sizes", "label"])]),
      ("sizing", .obj [.type ["object"], .properties [
        ("width", positiveInteger), ("height", positiveInteger),
        ("minWidth", positiveInteger), ("minHeight", positiveInteger),
        ("maxWidth", positiveInteger), ("maxHeight", positiveInteger), ("fit", string)]])]])]

/-- A MASL document in Bundle Mode, with native CID links. -/
def bundle : Document := ⟨maslDefs cidLink, .obj [.ref "masl", .required ["resources"]]⟩

def tileRoot : Schema :=
  .obj [.ref "masl", .required ["name", "resources"],
    .properties [("resources", .obj [.required ["/"]])]]

/-- A Web Tiles manifest with native CID links. -/
def tile : Document := ⟨maslDefs cidLink, tileRoot⟩

/-- A Web Tiles manifest as a CAR header: CAR's `version` and `roots` are required. -/
def tileCar : Document :=
  ⟨maslDefs cidLink, .obj [.allOf [tileRoot], .required ["version", "roots"]]⟩

/-- A Web Tiles manifest inside an AT record: resources point to blobs. -/
def tileAt : Document := ⟨maslDefs atBlob, tileRoot⟩

/-- Patterns used above: only `^/`. `prefixRegex` decides it exactly. -/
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

/-- Resource paths whose `header` value is a string naming no *other* resource. -/
def danglingHeader (header : String) (v : Value Link) : List String :=
  match member? v "resources" with
  | some (.object ms) => ms.filterMap fun m =>
      match member? m.2 header with
      | some (.string target) =>
        if target != m.1 && (ms.map (·.1)).contains target then none else some m.1
      | _ => none
  | _ => []

/-- Resources whose `sourcemap` names no resource; MASL says to ignore that header. -/
def ignoredSourcemaps (v : Value Link) : List String := danglingHeader "sourcemap" v

/-- Every `speculation-rules` value names a resource (a MASL "must" without an ignore clause). -/
def speculationRulesResolve (v : Value Link) : Bool := (danglingHeader "speculation-rules" v).isEmpty

/-- The Web Tiles lexicon's `maxLength` limits, in UTF-8 bytes as Lexicon counts them. -/
def lexiconLengthsOk (v : Value Link) : Bool :=
  [("name", 1000), ("description", 3000)].all fun (field, limit) =>
    match member? v field with
    | some (.string s) => decide (s.utf8ByteSize ≤ limit)
    | _ => true

end Checks

end Silmaril.Formats.JsonSchema.MaslBundle
