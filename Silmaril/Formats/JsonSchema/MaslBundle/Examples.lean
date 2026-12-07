module

import Silmaril.Formats.JsonSchema.MaslBundle.Defs
import Silmaril.Formats.JsonSchema.Dasl.Thms
import Silmaril.Formats.JsonSchema.MaslBundle.Thms
meta import Silmaril.Formats.JsonSchema.MaslBundle.Defs
import Silmaril.Formats.JsonSchema.Load.Defs
meta import Silmaril.Formats.JsonSchema.Load.Defs

/-! Worked validation examples for the MASL Bundle and Web Tiles schemas. AST and JSON-text
verdicts are checked by the kernel, DRISL-byte verdicts by `#guard`. Links in the AST examples
are `Nat` stand-ins; the byte-level examples use real DRISL CIDs. -/

namespace Silmaril.Formats.JsonSchema.MaslBundle

open Silmaril.Formats Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Dasl

private abbrev V := Value Nat

private def check (doc : Document) (v : V) : Option Bool := validate (dialect Nat) doc 16 v

private def author (doc : Document) (v : V) : Option Bool := authoring doc 16 v

private def entry (cid : Nat) (type : String) (extra : List (String × V) := []) : V :=
  .object ([("src", .leaf (.link cid)), ("content-type", .string type)] ++ extra)

/-- The second Bundle Mode example of MASL "HTTP Headers". -/
private def myDoc : V := .object [
  ("name", .string "My Doc"),
  ("resources", .object [
    ("/", entry 1 "text/html" [("content-language", .string "fr")]),
    ("/interactive.js", entry 2 "application/javascript"
      [("sourcemap", .string "/interactive.js.map")]),
    ("/interactive.js.map", entry 3 "application/json"),
    ("/picture.jpg", entry 4 "image/jpeg")])]

example : check bundle myDoc = some true := by decide +kernel
example : check tile myDoc = some true := by decide +kernel
example : author tile myDoc = some true := by decide +kernel
example : consumerDroppedTargets myDoc = [] := by decide +kernel

/-- A bundle without `/` is MASL but not a tile. -/
private def noRoot : V :=
  .object [("name", .string "x"), ("resources", .object [("/a.html", entry 1 "text/html")])]

example : check bundle noRoot = some true := by decide +kernel
example : check tile noRoot = some false := by decide +kernel

/-- Paths must start with `/`. -/
example : check bundle (.object [("resources", .object [("a.html", entry 1 "text/html")])]) =
    some false := by decide +kernel

/-- The readability convention `{"$link": …}` is JSON, not a CID: a schema over DASL sees an
object where it requires a `cid-link`. -/
private def jsonLinkTile : V := .object [("name", .string "x"),
  ("resources", .object [("/", .object [("src", .object [("$link", .string "bafkrei")])])])]

example : check tile jsonLinkTile = some false := by decide +kernel

/-- On AT, `src` is a blob reference instead of a CID. -/
private def atEntry : V := .object [
  ("src", .object [("$type", .string "blob"), ("ref", .leaf (.link 7)), ("size", .number 20),
    ("mimeType", .string "application/octet-stream")]),
  ("content-type", .string "text/html")]

private def atTile : V := .object [("name", .string "x"), ("resources", .object [("/", atEntry)])]

example : check tileAt atTile = some true := by decide +kernel
example : check tile atTile = some false := by decide +kernel
example : check tileAt myDoc = some false := by decide +kernel

/-- CAR headers need `version` 1 and `roots` of CIDs. -/
private def carTile (version : Rat) : V := .object [("name", .string "x"),
  ("resources", .object [("/", entry 1 "text/html")]), ("version", .number version),
  ("roots", .array [.leaf (.link 1)])]

example : check tileCar (carTile 1) = some true := by decide +kernel
example : check tileCar (carTile 2) = some false := by decide +kernel
example : check tileCar myDoc = some false := by decide +kernel

/-- `$type`, `prev` and `sizing`. -/
private def withMember (k : String) (x : V) : V :=
  .object [("name", .string "x"), ("resources", .object [("/", entry 1 "text/html")]), (k, x)]

example : check tile (withMember "$type" (.string "ing.dasl.masl")) = some true := by decide +kernel
/-- Root `sourcemap` / `speculation-rules` are authoring errors in both modes. -/
example : check tile (withMember "sourcemap" (.string "/")) = some false := by decide +kernel
example : check bundle (.object [("src", .leaf (.link 1)), ("speculation-rules", .string "/")]) =
    some false := by decide +kernel
/-- Root headers must be strings; a top-level `src` must be a link even in Bundle Mode. -/
example : check tile (withMember "content-type" (.number 1)) = some false := by decide +kernel
example : check tile (withMember "src" (.string "bafkrei")) = some false := by decide +kernel
example : check tile (withMember "$type" (.string "app.bsky.feed.post")) = some false := by
  decide +kernel
example : check tile (withMember "prev" (.leaf (.link 9))) = some true := by decide +kernel
example : check tile (withMember "prev" (.leaf (.bytes [1]))) = some false := by decide +kernel
example : check tile
    (withMember "sizing" (.object [("width", .number 320), ("fit", .string "height")])) =
    some true := by decide +kernel
example : check tile (withMember "sizing" (.object [("width", .number 0)])) = some false := by
  decide +kernel
example : check tile (withMember "sizing" (.object [("width", .number (1 / 2))])) = some false := by
  decide +kernel

/-- An icon naming no resource satisfies the schema but not authoring. -/
private def strayIcon : V := withMember "icons" (.array [.object [("src", .string "/unicorn.svg")]])

example : check tile strayIcon = some true := by decide +kernel
example : author tile strayIcon = some false := by decide +kernel
example : imagesResolve myDoc = true := by decide +kernel
/-- An icon `type` "must not be used". -/
example : check tile (withMember "icons" (.array [.object [("src", .string "/"),
    ("type", .string "image/png")]])) = some false := by decide +kernel

/-- A dangling `sourcemap`: the schema cannot see it, authoring rejects it, and a consumer
drops the header and keeps the bundle. -/
private def danglingMap : V := .object [("name", .string "x"), ("resources", .object [
  ("/", entry 1 "text/html" [("sourcemap", .string "/missing.map")])])]

example : check tile danglingMap = some true := by decide +kernel
example : author tile danglingMap = some false := by decide +kernel
example : consumerDroppedTargets danglingMap = [("/", "sourcemap")] := by decide +kernel

private def danglingRules : V := .object [("name", .string "x"), ("resources", .object [
  ("/", entry 1 "text/html" [("speculation-rules", .string "/rules.json")])])]

example : author tile danglingRules = some false := by decide +kernel
example : consumerDroppedTargets danglingRules = [("/", "speculation-rules")] := by decide +kernel

/-- "Another resource": a resource cannot name itself. -/
example : consumerDroppedTargets (.object [("resources", .object [
    ("/a.js", entry 1 "text/javascript" [("sourcemap", .string "/a.js")])])] : V) =
    [("/a.js", "sourcemap")] := by decide +kernel

/-! ## AT blobs: DRISL tag 42 versus AT JSON `$link` -/

/-- Blob fields as the AT data model requires them: `mimeType` non-empty, `size` in `[0, 2^63)`,
other keys only with `$`. -/
private def atWith (fields : List (String × V)) : V := .object [("name", .string "x"),
  ("resources", .object [("/", .object [("src", .object fields)])])]

private def blobFields (ref : V) : List (String × V) :=
  [("$type", .string "blob"), ("ref", ref), ("mimeType", .string "text/html"), ("size", .number 20)]

example : check tileAt (atWith (blobFields (.leaf (.link 7)))) = some true := by decide +kernel
example : check tileAt (atWith ((blobFields (.leaf (.link 7))).take 3)) = some false := by
  decide +kernel
example : check tileAt (atWith ((blobFields (.leaf (.link 7))).set 2 ("mimeType", .string ""))) =
    some false := by decide +kernel
example : check tileAt (atWith ((blobFields (.leaf (.link 7))).set 3 ("size", .number (2 ^ 63)))) =
    some false := by decide +kernel
example : check tileAt (atWith (blobFields (.leaf (.link 7)) ++ [("$ext", .bool true)])) =
    some true := by decide +kernel
example : check tileAt (atWith (blobFields (.leaf (.link 7)) ++ [("ext", .bool true)])) =
    some false := by decide +kernel

/-- The AT JSON form is accepted only by `tileAtJson`, the DRISL form only by `tileAt`, and the
hybrid (a tag-42 link inside `$link`) by neither. -/
private def jsonRef : V := .object [("$link", .string "bafkreicknles2uzv7sruakcbjtn5pnoc4rq")]
private def hybridRef : V := .object [("$link", .leaf (.link 7))]

example : check tileAtJson (atWith (blobFields jsonRef)) = some true := by decide +kernel
example : check tileAt (atWith (blobFields jsonRef)) = some false := by decide +kernel
example : check tileAtJson (atWith (blobFields (.leaf (.link 7)))) = some false := by decide +kernel
example : check tileAt (atWith (blobFields hybridRef)) = some false := by decide +kernel
example : check tileAtJson (atWith (blobFields hybridRef)) = some false := by decide +kernel

/-- The `raw` codec, read from the link (here a stand-in reader). -/
example : atBlobCodecOk (fun n => some (UInt8.ofNat n)) (atWith (blobFields (.leaf (.link 0x55)))) =
    true := by decide +kernel
example : atBlobCodecOk (fun n => some (UInt8.ofNat n)) (atWith (blobFields (.leaf (.link 0x71)))) =
    false := by decide +kernel

example : atLexiconLengthsOk myDoc = true := by decide +kernel
example : atLexiconLengthsOk
    (withMember "description" (.string (String.ofList (List.replicate 3001 'a')))) = false := by
  decide +kernel

/-! ## From bytes -/

private def utf8 (text : String) : Bytes := ⟨text.toUTF8⟩

/-- A JSON text has no CIDs, so no JSON text is a tile; the JSON reading of the readability
convention is rejected exactly as its DASL reading is (`Dasl.valid_dasl_iff_json`). -/
example : validateJsonBytes (Dialect.json prefixRegex) tile 16
    (utf8 "{\"name\":\"x\",\"resources\":{\"/\":{\"src\":{\"$link\":\"bafkrei\"}}}}") =
    some false := by decide +kernel

/-- An AT JSON record's tile, from JSON text. -/
example : validateJsonBytes (Dialect.json prefixRegex) tileAtJson 16
    (utf8 ("{\"name\":\"x\",\"resources\":{\"/\":{\"src\":{\"$type\":\"blob\"," ++
      "\"ref\":{\"$link\":\"bafkrei\"},\"mimeType\":\"text/html\",\"size\":20}," ++
      "\"content-type\":\"text/html\"}}}")) = some true := by decide +kernel

/-- Pure JSON validation: the `sizing` member's schema on a JSON text. -/
private def sizing : Document := ⟨maslDefs cidLink cidLink,
  .obj [.ref "masl", .properties [("sizing", .obj [.required ["width"]])]]⟩

example : validateJsonBytes (Dialect.json prefixRegex) sizing 16
    (utf8 "{\"sizing\":{\"width\":3.2e2,\"fit\":\"both\"}}") = some true := by decide +kernel
example : validateJsonBytes (Dialect.json prefixRegex) sizing 16
    (utf8 "{\"sizing\":{\"width\":-1}}") = some false := by decide +kernel

/-- DRISL bytes of `{"name": "t", "resources": {"/": {"src": CID}}}`, keys in DRISL order, with a
DASL CID (CIDv1, raw codec, SHA-256, a zero digest). -/
private def drislTile : List UInt8 :=
  [0xA2, 0x64] ++ "name".toUTF8.toList ++ [0x61, 0x74, 0x69] ++ "resources".toUTF8.toList ++
    [0xA1, 0x61, 0x2F, 0xA1, 0x63] ++ "src".toUTF8.toList ++
    [0xD8, 0x2A, 0x58, 0x25, 0x00, 0x01, 0x55, 0x12, 0x20] ++ List.replicate 32 0

#guard validateDrislBytes .dasl (Dasl.dialect prefixRegex) tile 16 drislTile == some true

-- The same bytes with keys out of DRISL order are not DRISL, so nothing is validated.
#guard validateDrislBytes .dasl (Dasl.dialect prefixRegex) tile 16
    ([0xA2, 0x69] ++ "resources".toUTF8.toList ++ (drislTile.drop 18) ++ [0x64] ++
      "name".toUTF8.toList ++ [0x61, 0x74]) == none

-- A CID with a BLAKE3 multihash is BDASL, not DASL: the DASL reader rejects it.
#guard validateDrislBytes .dasl (Dasl.dialect prefixRegex) tile 16
    (drislTile.set 33 0x1E) == none
#guard validateDrislBytes .bdasl (Dasl.dialect prefixRegex) tile 16
    (drislTile.set 33 0x1E) == some true

-- The core of `tile` written as a JSON schema document, loaded from bytes with the DASL options
-- and applied to the same DRISL bytes.
private def tileText : Bytes := utf8 ("{\"$defs\":{\"resource\":{\"type\":\"object\"," ++
  "\"required\":[\"src\"],\"properties\":{\"src\":{\"type\":\"cid-link\"}," ++
  "\"content-type\":{\"type\":\"string\"}}},\"resources\":{\"type\":\"object\"," ++
  "\"propertyNames\":{\"pattern\":\"^/\"},\"additionalProperties\":{\"$ref\":\"#/$defs/resource\"}}}," ++
  "\"type\":\"object\",\"required\":[\"name\",\"resources\"],\"properties\":{" ++
  "\"name\":{\"type\":\"string\"},\"resources\":{\"$ref\":\"#/$defs/resources\",\"required\":[\"/\"]}}}")

#guard Load.validateDrisl .dasl prefixRegex 16 tileText drislTile == .outcome .valid
#guard Load.validateDrisl .dasl prefixRegex 16 tileText
    ([0xA1, 0x64] ++ "name".toUTF8.toList ++ [0x61, 0x74]) == .outcome .invalid

-- `version` 1.0 as a DRISL float: the schema sees the number 1, the DRISL check rejects it.
private def drislVersionFloat : List UInt8 :=
  [0xA1, 0x67] ++ "version".toUTF8.toList ++ [0xFB, 0x3F, 0xF0, 0, 0, 0, 0, 0, 0]

#guard validateDrislBytes .dasl (Dasl.dialect prefixRegex)
    ⟨maslDefs cidLink cidLink, Schema.ref "masl"⟩ 16 drislVersionFloat == some true
#guard ((Cbor.Drisl.parseCbor? Cbor.Drisl.drislCbor (Cbor.Drisl.Cid.codec .dasl)
    drislVersionFloat).map drislVersionInteger) == some false
#guard ((Cbor.Drisl.parseCbor? Cbor.Drisl.drislCbor (Cbor.Drisl.Cid.codec .dasl)
    ([0xA1, 0x67] ++ "version".toUTF8.toList ++ [0x01])).map drislVersionInteger) == some true

end Silmaril.Formats.JsonSchema.MaslBundle
