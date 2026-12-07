module

meta import Silmaril.Formats.Atproto.Blob.Defs
meta import Silmaril.Formats.Cbor.Drisl.Debug.Text.Defs

/-! Blob references against `bluesky-social/atproto-interop-tests@056e5741` (CC0):
`data-model/data-model-fixtures.json` (sha256 `f2cf611f…975d`) and
`data-model/data-model-invalid.json` (sha256 `4511bb0b…c887`), checked when this module is
built. JSON text is read with the existing ATProto-shaped text codec (`Debug.atprotoCodec`, no
key escaping), CBOR with `Drisl.parseCbor? i64Cbor`. CIDs are DASL CIDs. -/

meta section

namespace Silmaril.Formats.Atproto.BlobConformance

open Silmaril.Formats Silmaril.Formats.Atproto Silmaril.Formats.Cbor.Drisl

def cid : CidCodec (Cid .dasl) := Cid.codec .dasl

def json (text : String) : Option (OrderedATProto (Cid .dasl)) :=
  Debug.parseText? (Debug.atprotoCodec .dasl) .none ⟨text.toUTF8⟩

def summary (blob : BlobRef (Cid .dasl)) : String × String × Int :=
  (cid.render blob.ref, blob.mimeType, blob.size.toInt)

/-- The fixture with a link, bytes and a blob: its `cbor_base64`, decoded. -/
def fixtureCbor : List UInt8 := [163, 97, 97, 216, 42, 88, 37, 0, 1, 113, 18, 32, 101, 6, 42, 90,
  90, 0, 252, 22, 215, 60, 105, 68, 35, 124, 203, 193, 91, 28, 74, 114, 52, 72, 147, 54, 137, 29, 9,
  23, 65, 162, 57, 208, 97, 98, 88, 32, 156, 81, 17, 142, 242, 203, 139, 15, 106, 155, 142, 73, 174,
  161, 253, 65, 60, 242, 11, 98, 238, 213, 118, 248, 157, 238, 190, 176, 26, 194, 204, 141, 97, 99,
  164, 99, 114, 101, 102, 216, 42, 88, 37, 0, 1, 85, 18, 32, 66, 88, 207, 255, 120, 246, 19, 105,
  118, 151, 86, 63, 146, 108, 145, 229, 211, 87, 77, 46, 162, 90, 231, 237, 146, 214, 235, 252, 35,
  163, 136, 158, 100, 115, 105, 122, 101, 25, 39, 16, 101, 36, 116, 121, 112, 101, 100, 98, 108, 111,
  98, 104, 109, 105, 109, 101, 84, 121, 112, 101, 106, 105, 109, 97, 103, 101, 47, 106, 112, 101, 103]

def fixtureJson : String :=
  "{\"a\":{\"$link\":\"bafyreidfayvfuwqa7qlnopdjiqrxzs6blmoeu4rujcjtnci5beludirz2a\"}," ++
  "\"b\":{\"$bytes\":\"nFERjvLLiw9qm45JrqH9QTzyC2Lu1Xb4ne6+sBrCzI0\"}," ++
  "\"c\":{\"$type\":\"blob\",\"ref\":{\"$link\":\"bafkreiccldh766hwcnuxnf2wh6jgzepf2nlu2lvcllt63eww5p6chi4ity\"}," ++
  "\"mimeType\":\"image/jpeg\",\"size\":10000}}"

def expected : String × String × Int :=
  ("bafkreiccldh766hwcnuxnf2wh6jgzepf2nlu2lvcllt63eww5p6chi4ity", "image/jpeg", 10000)

def fromCbor : Option (List (BlobRef (Cid .dasl))) :=
  (parseCbor? i64Cbor cid fixtureCbor).bind (blobRefs? cid)

-- The fixture's one blob, from CBOR and from JSON.
#guard (fromCbor.map (·.map summary)) = some [expected]
#guard ((json fixtureJson).bind (blobRefs? cid)).map (·.map summary) = some [expected]
-- The written node is the fixture's `c` value, byte for byte (it starts at offset 82).
#guard (fromCbor.bind fun blobs => blobs.head?.bind fun blob => renderCbor? i64Cbor cid blob.toModel) =
  some (fixtureCbor.drop 82)

-- `data-model-invalid.json`: both blob cases are rejected; the text itself parses.
def invalidStringSize : String :=
  "{\"blb\":{\"$type\":\"blob\",\"ref\":{\"$link\":\"bafkreiccldh766hwcnuxnf2wh6jgzepf2nlu2lvcllt63eww5p6chi4ity\"}," ++
  "\"mimeType\":\"image/jpeg\",\"size\":\"10000\"}}"
def invalidMissingKey : String := "{\"blb\":{\"$type\":\"blob\",\"mimeType\":\"image/jpeg\",\"size\":10000}}"

#guard (json invalidStringSize).isSome && ((json invalidStringSize).bind (blobRefs? cid)).isNone
#guard (json invalidMissingKey).isSome && ((json invalidMissingKey).bind (blobRefs? cid)).isNone

/-! Generic constraints beyond the vectors. -/

def blobJson (ref mime size extra : String) : String :=
  "{\"$type\":\"blob\",\"ref\":{\"$link\":\"" ++ ref ++ "\"},\"mimeType\":\"" ++ mime ++
    "\",\"size\":" ++ size ++ extra ++ "}"

def readBlob (text : String) : Option (String × String × Int) :=
  ((json text).bind (BlobRef.ofModel? cid)).map summary

def rawRef : String := "bafkreiccldh766hwcnuxnf2wh6jgzepf2nlu2lvcllt63eww5p6chi4ity"
-- A DRISL (`0x71`) CID is a link but not a blob CID.
def drislRef : String := "bafyreidfayvfuwqa7qlnopdjiqrxzs6blmoeu4rujcjtnci5beludirz2a"

#guard readBlob (blobJson rawRef "image/jpeg" "10000" "") = some expected
#guard readBlob (blobJson rawRef "application/octet-stream" "0" "") = some (rawRef, "application/octet-stream", 0)
#guard readBlob (blobJson drislRef "image/jpeg" "10000" "") = none
#guard readBlob (blobJson rawRef "" "10000" "") = none
#guard readBlob (blobJson rawRef "image/jpeg" "-1" "") = none
-- Unknown `$` fields are ignored; other unknown fields are not.
#guard readBlob (blobJson rawRef "image/jpeg" "10000" ",\"$future\":1") = some expected
#guard readBlob (blobJson rawRef "image/jpeg" "10000" ",\"alt\":\"x\"") = none
-- `$type` must be exactly `blob`.
#guard readBlob ("{\"$type\":\"Blob\",\"ref\":{\"$link\":\"" ++ rawRef ++
  "\"},\"mimeType\":\"image/jpeg\",\"size\":10000}") = none
-- A blob nested in a list, after a non-blob object, is found in document order.
#guard ((json ("{\"xs\":[{\"$type\":\"app.example.thing\"}," ++ blobJson rawRef "image/png" "1" "" ++
    "]}")).bind (blobRefs? cid)).map (·.map summary) = some [(rawRef, "image/png", 1)]

/-! Legacy references are read only when asked for. -/

def legacy : String := "{\"cid\":\"" ++ rawRef ++ "\",\"mimeType\":\"image/jpeg\"}"

#guard ((json legacy).bind (LegacyBlobRef.ofModel? cid)).map (fun blob => (cid.render blob.cid, blob.mimeType)) =
  some (rawRef, "image/jpeg")
#guard ((json legacy).bind (blobRefs? cid)) = some []

/-! Consistency with bytes: SHA-256 of `hello world`, cross-checked with Python `hashlib`. -/

def hello : List UInt8 := "hello world".toUTF8.toList

#guard (BlobRef.ofBytes? "text/plain" hello).map summary =
  some ("bafkreifzjut3te2nhyekklss27nh3k72ysco7y32koao5eei66wof36n5e", "text/plain", 11)
#guard ((BlobRef.ofBytes? "text/plain" hello).map fun blob => blob.describes cid hello) = some true
#guard ((BlobRef.ofBytes? "text/plain" hello).map fun blob => blob.describes cid (hello ++ [0])) = some false
#guard (BlobRef.ofBytes? "" hello).isNone

end Silmaril.Formats.Atproto.BlobConformance
