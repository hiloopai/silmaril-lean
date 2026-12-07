module

import Silmaril.Formats.Dasl.Masl.Thms
import Silmaril.Formats.Dasl.Masl.TileThms
import Silmaril.Formats.Cbor.Drisl.Model.Thms

/-! Kernel-checked examples and regressions for MASL and Web Tiles. Each
`example` is decided by the kernel on a concrete document or byte string. -/

namespace Silmaril.Formats.Dasl.Masl.Examples

open Silmaril.Formats
open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Dasl.Masl

/-- A raw-codec (0x55) CID, base32 `bafkreavlzu`. -/
def rawCid : Masl.Cid := ⟨[1, 0x55, 0x12, 2, 0xab, 0xcd], by decide⟩
/-- A DRISL-codec (0x71) CID. -/
def drislCid : Masl.Cid := ⟨[1, 0x71, 0x12, 2, 0x01, 0x02], by decide⟩

def str (text : String) : Value := .scalar (.data (.string text))
def lnk (cid : Masl.Cid) : Value := .scalar (.link cid)
def num (value : UInt64) : Value := .scalar (.data (.number (.integer (.uint value))))
def neg (value : UInt64) : Value := .scalar (.data (.number (.integer (.nint value))))
def objTail : List (String × Value) → RawSyn String Masl.Scalar .obj
  | [] => .objNil
  | (key, value) :: rest => .objCons key value (objTail rest)
def arrTail : List Value → RawSyn String Masl.Scalar .arr
  | [] => .nil
  | value :: rest => .cons value (arrTail rest)
def obj (entries : List (String × Value)) : Value := .map (objTail entries)
def arr (values : List Value) : Value := .list (arrTail values)

def headerOf (model : Option Effective) (target name : String) : Option String :=
  (model.bind (·.resource? target)).bind fun resource => header? resource.headers name

/-! ## Single Mode and CAR -/

def single : Value := obj [("src", lnk rawCid), ("content-type", str "application/pdf")]

example : validate single = true := by decide +kernel
example : (effective? single).map (·.src) = some (some rawCid) := by decide +kernel
example : (effective? single).map (·.headers) = some [("content-type", "application/pdf")] := by
  decide +kernel

/-- Single mode has no `resources` map, so a `sourcemap` or `speculation-rules`
there can never name another resource: authoring rejects it, and a consumer
ignores it. -/
example : validate (obj [("src", lnk rawCid), ("sourcemap", str "/x.map")]) = false := by
  decide +kernel
example : validate (obj [("src", lnk rawCid), ("speculation-rules", str "/r.json")]) = false := by
  decide +kernel
example : (effective? (obj [("src", lnk rawCid), ("sourcemap", str "/x.map")])).map (·.headers) =
    some [] := by decide +kernel

/-- MASL validity does not require the CAR fields; the CAR header does. -/
example : carHeaderObligations single = false := by decide +kernel

def carDoc : Value :=
  obj [("name", str "Get in the CAR"), ("version", num 1), ("roots", arr [lnk drislCid]),
    ("resources", obj [("/", obj [("src", lnk rawCid)])])]

/-- Roots need not appear in `resources`. -/
example : carHeaderValid carDoc = true := by decide +kernel
example : carHeader? carDoc = some [drislCid] := by decide +kernel
example : carHeaderObligations (obj [("version", num 2), ("roots", arr [])]) = false := by decide +kernel
example : carHeaderObligations (obj [("version", num 1), ("roots", arr [str "b"])]) = false := by
  decide +kernel
example : (effective? carDoc).map (resourcesIn [rawCid]) = some true := by decide +kernel
example : (effective? carDoc).map (resourcesIn [drislCid]) = some false := by decide +kernel

/-! ## Raw versus effective `src` -/

/-- Bundle Mode with a top-level `src` link: authoring-valid, raw `src` kept,
effective `src` ignored. -/
def bundleWithSrc : Value :=
  obj [("src", lnk drislCid), ("resources", obj [("/", obj [("src", lnk rawCid)])])]

example : validate bundleWithSrc = true := by decide +kernel
example : (effective? bundleWithSrc).map (·.src) = some none := by decide +kernel
example : (effective? bundleWithSrc).map (·.mode) = some .bundle := by decide +kernel
example : ((model? bundleWithSrc).map (·.rawSrc)).isSome = true := by decide +kernel
example : (model? bundleWithSrc).map (·.src) = some none := by decide +kernel

/-- A non-link top-level `src` beside `resources` breaks authoring (the Lexicon
types `src` as `cid-link`) but not consumption. -/
def bundleWithStringSrc : Value :=
  obj [("src", str "nope"), ("resources", obj [("/", obj [("src", lnk rawCid)])])]

example : validate bundleWithStringSrc = false := by decide +kernel
example : (effective? bundleWithStringSrc).map (·.src) = some none := by decide +kernel
example : (effective? bundleWithStringSrc).map (·.resources.length) = some 1 := by decide +kernel

/-! ## Ineffective cross-resource headers (regressions) -/

/-- The MASL example: `sourcemap` names another resource. -/
def goodSourcemap : Value :=
  obj [("resources", obj [
    ("/interactive.js", obj [("src", lnk rawCid), ("content-type", str "application/javascript"),
      ("sourcemap", str "/interactive.js.map")]),
    ("/interactive.js.map", obj [("src", lnk rawCid), ("content-type", str "application/json")])])]

example : validate goodSourcemap = true := by decide +kernel
example : headerOf (effective? goodSourcemap) "/interactive.js" "sourcemap" =
    some "/interactive.js.map" := by decide +kernel

/-- `sourcemap` names a missing resource: not authoring-valid, but the bundle is
consumed and only that header is ignored. -/
def danglingSourcemap : Value :=
  obj [("resources", obj [
    ("/app.js", obj [("src", lnk rawCid), ("content-type", str "application/javascript"),
      ("sourcemap", str "https://evil.example/collect")])])]

example : validate danglingSourcemap = false := by decide +kernel
example : headerOf (effective? danglingSourcemap) "/app.js" "sourcemap" = none := by decide +kernel
example : headerOf (effective? danglingSourcemap) "/app.js" "content-type" =
    some "application/javascript" := by decide +kernel

/-- `speculation-rules` naming the resource itself. -/
def selfSpeculation : Value :=
  obj [("resources", obj [("/", obj [("src", lnk rawCid), ("speculation-rules", str "/")])])]

example : validate selfSpeculation = false := by decide +kernel
example : (effective? selfSpeculation).isSome = true := by decide +kernel
example : headerOf (effective? selfSpeculation) "/" "speculation-rules" = none := by decide +kernel

/-- A non-string `sourcemap`. -/
def numericSourcemap : Value :=
  obj [("resources", obj [("/", obj [("src", lnk rawCid), ("sourcemap", num 1)]),
    ("/m", obj [("src", lnk rawCid)])])]

example : validate numericSourcemap = false := by decide +kernel
example : headerOf (effective? numericSourcemap) "/" "sourcemap" = none := by decide +kernel

/-- A root `sourcemap` in Bundle Mode, even one naming an existing resource, breaks
authoring; consumers ignore root headers in Bundle Mode. -/
def rootSourcemap : Value :=
  obj [("sourcemap", str "/m"), ("resources", obj [("/", obj [("src", lnk rawCid)]),
    ("/m", obj [("src", lnk rawCid)])])]

example : validate rootSourcemap = false := by decide +kernel
example : (effective? rootSourcemap).map (·.headers) = some [] := by decide +kernel
example : (effective? rootSourcemap).map (·.resources.length) = some 2 := by decide +kernel
example : validate (obj [("speculation-rules", str "/m"), ("resources", obj [
    ("/", obj [("src", lnk rawCid)]), ("/m", obj [("src", lnk rawCid)])])]) = false := by
  decide +kernel

/-- Headers in other casing, `content-encoding`, unlisted fields and root
headers in Bundle Mode are all ignored. -/
def ignoredHeaders : Value :=
  obj [("content-type", str "text/plain"), ("resources", obj [("/", obj [("src", lnk rawCid),
    ("Content-Type", str "text/html"), ("content-encoding", str "gzip"),
    ("my-app-v1", obj []), ("content-language", str "fr")])])]

example : validate ignoredHeaders = true := by decide +kernel
example : (effective? ignoredHeaders).map (·.headers) = some [] := by decide +kernel
example : ((effective? ignoredHeaders).bind (·.resource? "/")).map (·.headers) =
    some [("content-language", "fr")] := by decide +kernel

/-- Structural failures still reject for consumers. -/
example : effective? (obj [("resources", obj [("relative", obj [("src", lnk rawCid)])])]) |>.isNone
    := by decide +kernel
example : effective? (obj [("resources", obj [("/", obj [("content-type", str "x")])])]) |>.isNone
    := by decide +kernel
example : effective? (obj [("src", str "b")]) |>.isNone := by decide +kernel

/-! ## Canonical bytes

The DRISL round-trip theorem turns a kernel-checked encoding into a parse
result, so each example below is about the actual byte string. -/

theorem parse_of_emit {tree : Value} {bytes : List UInt8}
    (encodable : (emitModel drislCbor (Cid.codec .any) false tree).Encodable)
    (order : canonicalMaps (emitModel drislCbor (Cid.codec .any) false tree) = true)
    (emit : (emitModel drislCbor (Cid.codec .any) false tree).encode = bytes) :
    parseCbor? drislCbor (Cid.codec .any) bytes = some tree :=
  emit ▸ (drisl_ordered_roundtrip .any tree encodable order).2

def singleDoc : Value := obj [("src", lnk rawCid)]

/-- `{"src": 42(h'00 01 55 12 02 ab cd')}` -/
def singleBytes : List UInt8 :=
  [0xa1, 0x63, 0x73, 0x72, 0x63, 0xd8, 0x2a, 0x47, 0x00, 0x01, 0x55, 0x12, 0x02, 0xab, 0xcd]

theorem singleBytes_parse : parseCbor? drislCbor (Cid.codec .any) singleBytes = some singleDoc :=
  parse_of_emit
    (by simp [singleDoc, obj, objTail, lnk, emitModel, emitLeaf, Cbor.Value.Encodable,
      Cbor.MapEncodable, utf8Value, Cid.codec]; decide)
    (by decide +kernel) (by decide +kernel)

example : (parse? singleBytes).map (·.src) = some (some rawCid) := by
  rw [parse?, singleBytes_parse]; decide +kernel
example : (parseEffective? singleBytes).map (·.mode) = some .single := by
  rw [parseEffective?, singleBytes_parse]; decide +kernel
example : render? ⟨singleDoc, .single, some (lnk rawCid), some rawCid, []⟩ = some singleBytes := by
  have valid : validate singleDoc = true := by decide +kernel
  simp only [render?, valid, ↓reduceIte]
  exact drisl_render_of_parse .any singleBytes_parse

def bundleDoc : Value :=
  obj [("src", lnk drislCid), ("resources", obj [("/", obj [("src", lnk rawCid)])])]

/-- `{"src": 42(drislCid), "resources": {"/": {"src": 42(rawCid)}}}` in DRISL
key order (shorter key first). -/
def bundleBytes : List UInt8 :=
  [0xa2, 0x63, 0x73, 0x72, 0x63, 0xd8, 0x2a, 0x47, 0x00, 0x01, 0x71, 0x12, 0x02, 0x01, 0x02,
    0x69, 0x72, 0x65, 0x73, 0x6f, 0x75, 0x72, 0x63, 0x65, 0x73,
    0xa1, 0x61, 0x2f, 0xa1, 0x63, 0x73, 0x72, 0x63, 0xd8, 0x2a, 0x47, 0x00, 0x01, 0x55, 0x12, 0x02,
    0xab, 0xcd]

theorem bundleBytes_parse : parseCbor? drislCbor (Cid.codec .any) bundleBytes = some bundleDoc :=
  parse_of_emit
    (by simp [bundleDoc, obj, objTail, lnk, emitModel, emitLeaf, Cbor.Value.Encodable,
      Cbor.MapEncodable, utf8Value, Cid.codec]; decide)
    (by decide +kernel) (by decide +kernel)

example : (parseEffective? bundleBytes).map (·.src) = some none := by
  rw [parseEffective?, bundleBytes_parse]; decide +kernel
example : (parseEffective? bundleBytes).map (·.resources.map (·.src)) = some [rawCid] := by
  rw [parseEffective?, bundleBytes_parse]; decide +kernel
example : ((parse? bundleBytes).bind (·.rawSrc)).isSome = true := by
  rw [parse?, bundleBytes_parse]; decide +kernel

/-- The same map with keys in the wrong order is not canonical DRISL. -/
example : ([0xa2, 0x69, 0x72, 0x65, 0x73, 0x6f, 0x75, 0x72, 0x63, 0x65, 0x73,
    0xa0, 0x63, 0x73, 0x72, 0x63, 0xf6] : List UInt8) ∉ Cbor.Drisl.language .drislExactCid := by
  decide +kernel

/-! ## Web Tiles -/

def tile : Value :=
  obj [("name", str "A Simple Page"), ("resources", obj [
    ("/", obj [("src", lnk rawCid), ("content-type", str "text/html"),
      ("speculation-rules", str "/rules.json")]),
    ("/rules.json", obj [("src", lnk rawCid), ("content-type", str "application/speculationrules+json")])])]

example : tileManifest tile = true := by decide +kernel
example : (tile? tile).isSome = true := by decide +kernel
/-- The execution context drops `speculation-rules` even when MASL keeps it. -/
example : ((tile? tile).bind (·.resource? "/")).map tileHeaders =
    some [("content-type", "text/html")] := by decide +kernel
example : (tile? (obj [("resources", obj [("/", obj [("src", lnk rawCid)])])])).isNone := by decide +kernel
example : (tile? (obj [("name", str "n"), ("resources", obj [("/a", obj [("src", lnk rawCid)])])]))
    |>.isNone := by decide +kernel

/-! ## AT blob representations -/

def cborBlob (cid : Masl.Cid) (size : Value) (mime : String) : Value :=
  obj [("$type", str "blob"), ("ref", lnk cid), ("size", size), ("mimeType", str mime)]

/-- The JSON form: `ref` is `{"$link": "bafkreavlzu"}`. -/
def jsonBlob : Value :=
  obj [("$type", str "blob"), ("ref", obj [("$link", str "bafkreavlzu")]), ("size", num 20),
    ("mimeType", str "application/octet-stream")]

/-- A tag-42 link inside a `$link` map: neither representation. -/
def hybridBlob : Value :=
  obj [("$type", str "blob"), ("ref", obj [("$link", lnk rawCid)]), ("size", num 20),
    ("mimeType", str "application/octet-stream")]

example : atBlobCbor? (cborBlob rawCid (num 20) "application/octet-stream") =
    some ⟨rawCid, "application/octet-stream", 20⟩ := by decide +kernel
example : atBlobJson? (cborBlob rawCid (num 20) "application/octet-stream") = none := by decide +kernel
example : atBlobJson? jsonBlob = some ⟨rawCid, "application/octet-stream", 20⟩ := by decide +kernel
example : atBlobCbor? jsonBlob = none := by decide +kernel
example : atBlobCbor? hybridBlob = none := by decide +kernel
example : atBlobJson? hybridBlob = none := by decide +kernel
example : atBlobCbor? (cborBlob rawCid (neg 0) "x") = none := by decide +kernel
example : atBlobCbor? (cborBlob rawCid (num 20) "") = none := by decide +kernel
/-- Sizes beyond signed 64 bits, and non-`$` extra keys, are not AT blobs;
unknown `$` fields are ignored. -/
example : atBlobCbor? (cborBlob rawCid (num 0x8000000000000000) "x") = none := by decide +kernel
example : atBlobCbor? (cborBlob rawCid (num 0x7fffffffffffffff) "x") =
    some ⟨rawCid, "x", 0x7fffffffffffffff⟩ := by decide +kernel
example : atBlobCbor? (obj [("$type", str "blob"), ("ref", lnk rawCid), ("size", num 1),
    ("mimeType", str "x"), ("extra", num 0)]) = none := by decide +kernel
example : atBlobCbor? (obj [("$type", str "blob"), ("ref", lnk rawCid), ("size", num 1),
    ("mimeType", str "x"), ("$ext", num 0)]) = some ⟨rawCid, "x", 1⟩ := by decide +kernel
/-- Blob links must use the `raw` codec. -/
example : ((atBlobCbor? (cborBlob drislCid (num 2) "x")).map AtBlob.strict) = some false := by
  decide +kernel

def atTile : Value :=
  obj [("name", str "AT tile"), ("resources", obj [
    ("/", obj [("src", cborBlob rawCid (num 20) "application/octet-stream"),
      ("content-type", str "text/html")])])]

example : atTileManifest atTile = true := by decide +kernel
example : tileManifest atTile = false := by decide +kernel
example : (tileWith? atCbor atTile).map (·.resources.map (·.src)) = some [rawCid] := by decide +kernel
example : atResources? atBlobCbor? atTile = some [("/", ⟨rawCid, "application/octet-stream", 20⟩)]
    := by decide +kernel

/-- The pre-correction shape (`ref.$link` holding a tag-42 link) is rejected. -/
example : atTileManifest (obj [("name", str "AT tile"), ("resources", obj [
    ("/", obj [("src", hybridBlob)])])]) = false := by decide +kernel

example : atTileManifestJson (obj [("name", str "AT tile"), ("resources", obj [
    ("/", obj [("src", jsonBlob)])])]) = true := by decide +kernel

/-! ## Declared size versus verified acquisition -/

/-- A declared size that matches the bytes while the CID does not. -/
example : sizeMatches ⟨rawCid, "x", 2⟩ [0, 0] = true ∧
    verifiedAcquisition (fun _ => drislCid) rawCid [0, 0] = false := by decide +kernel

end Silmaril.Formats.Dasl.Masl.Examples
