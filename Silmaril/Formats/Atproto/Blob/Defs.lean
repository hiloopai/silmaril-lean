module

public import Silmaril.Formats.Cbor.Drisl.Model.Defs
public import Silmaril.Crypto.SHA256

/-!
# AT Protocol blob references over the typed DRISL data model

A `blob` node (`atproto-data-model`, "`blob` Type"; `atproto-blob`, "Blob Metadata") is a map
with exactly these protocol fields:

* `$type`: the string `blob` (not an NSID);
* `ref`: a link (CBOR tag 42) to a CID with the `raw` codec (`0x55`);
* `mimeType`: a nonempty string;
* `size`: a non-negative integer, the blob's length in bytes.

The model is `Drisl.OrderedATProto Link` (`Formats.Cbor.Drisl.Model`): ordered maps, signed
64-bit integers, no floats, and links parametric in a `CidCodec`. The CID profile is the
caller's: with `Cid .dasl` a blob reference has atproto's single "blessed" blob CID (version 1,
`raw`, SHA-256, 32-byte digest); `Cid .bdasl` would also admit BLAKE3. `CBOR` bytes are read
and written by the existing `Drisl.parseCbor?` and `Drisl.renderCbor?` with `i64Cbor`.

**Unknown fields.** The spec lists four fields and says implementations "should ignore unknown
`$` fields". `BlobRef.ofModel?` therefore accepts extra keys that start with `$` and rejects any
other key. `BlobRef.toModel` writes only the four fields, in DRISL key order.

**What a blob reference does not say.** It is generic: any blob, of any Lexicon. Lexicon
`blob` constraints (`accept` MIME patterns, `maxSize`) and Web Tiles constraints on the resources
a tile may reference are schema- and application-level, and are not checked here. Nor is the
MIME type checked against the bytes: "the same bytes [may] be valid for multiple MIME types".
Only the size and CID are "deterministic and must be valid and consistent": `BlobRef.describes`
checks them against given bytes (SHA-256). Nothing here fetches a blob or says which account or
host stores it; blobs are "always referenced and managed in the context of an individual account
(DID)", and that context is the caller's.

**Legacy blobs.** The deprecated `{cid, mimeType}` form ("can only be parsed for known
Lexicons", "should never write them") has its own reader, `LegacyBlobRef.ofModel?`, and is not
recognized by the schema-agnostic `blobRefs?`.
-/

@[expose] public section

namespace Silmaril.Formats.Atproto

open Silmaril.Formats.Cbor.Drisl

/-- The first member with the given key in an object tail. -/
def member? {S : Type} (key : String) : RawSyn String S .obj → Option (RawJson S)
  | .objNil => none
  | .objCons name value tail => if name = key then some value else member? key tail

/-- The raw codec (`0x55`), after CID version 1: the binary CID begins `01 55`. A CID codec is a
varint, and `0x55 < 0x80` is a one-byte varint. -/
def isRawCid {Link : Type} (cid : CidCodec Link) (link : Link) : Bool :=
  match cid.bytes link with
  | 0x01 :: 0x55 :: _ => true
  | _ => false

/-- A reference to a blob: a `raw` CID, a MIME type and a size in bytes. -/
structure BlobRef (Link : Type) where
  ref : Link
  mimeType : String
  size : Int64
  deriving DecidableEq

/-- The generic constraints of the `blob` type: a `raw` CID, a nonempty MIME type and a
non-negative size. -/
def BlobRef.wellFormed {Link : Type} (cid : CidCodec Link) (blob : BlobRef Link) : Bool :=
  isRawCid cid blob.ref && blob.mimeType != "" && decide (0 ≤ blob.size)

/-- The four protocol fields of a `blob` node. -/
def BlobRef.fields : List String := ["ref", "size", "$type", "mimeType"]

/-- The node, with the four fields in DRISL key order (shorter encoded keys first). -/
def BlobRef.toModel {Link : Type} (blob : BlobRef Link) : OrderedATProto Link :=
  .map (.objCons "ref" (.scalar (.link blob.ref))
    (.objCons "size" (.scalar (.data (.number blob.size)))
    (.objCons "$type" (.scalar (.data (.string "blob")))
    (.objCons "mimeType" (.scalar (.data (.string blob.mimeType))) .objNil))))

/-- Whether an object declares itself a blob: its `$type` member is the string `blob`. -/
def declaresBlob {Link : Type} (entries : RawSyn String (Scalar Int64 Link) .obj) : Bool :=
  match member? "$type" entries with
  | some (.scalar (.data (.string tag))) => tag == "blob"
  | _ => false

/-- Read a `blob` node's members: unique keys, only the four fields and `$`-prefixed extensions,
and well-formed values. -/
def BlobRef.ofEntries? {Link : Type} (cid : CidCodec Link)
    (entries : RawSyn String (Scalar Int64 Link) .obj) : Option (BlobRef Link) :=
  if decide entries.keys.Nodup && declaresBlob entries &&
      entries.keys.all (fun key => key ∈ BlobRef.fields || key.startsWith "$") then
    match member? "ref" entries, member? "mimeType" entries, member? "size" entries with
    | some (.scalar (.link ref)), some (.scalar (.data (.string mimeType))),
        some (.scalar (.data (.number size))) =>
      let blob : BlobRef Link := ⟨ref, mimeType, size⟩
      if blob.wellFormed cid then some blob else none
    | _, _, _ => none
  else none

def BlobRef.ofModel? {Link : Type} (cid : CidCodec Link) : OrderedATProto Link → Option (BlobRef Link)
  | .map entries => BlobRef.ofEntries? cid entries
  | _ => none

/-- The schema-agnostic blob references of a node, in document order, or `none` when some map
declares `$type: "blob"` but is not a well-formed blob. Such a node is invalid in the atproto
data model (interop `data-model-invalid.json`: "blob with string size", "blob with missing key").
The members of a blob node are not searched further. -/
def blobRefs? {Link : Type} (cid : CidCodec Link) :
    {index : JsonIx} → RawSyn String (Scalar Int64 Link) index → Option (List (BlobRef Link))
  | _, .scalar _ => some []
  | _, .list items => blobRefs? cid items
  | _, .map entries =>
    if declaresBlob entries then (fun blob => [blob]) <$> BlobRef.ofEntries? cid entries
    else blobRefs? cid entries
  | _, .nil => some []
  | _, .cons value tail => return (← blobRefs? cid value) ++ (← blobRefs? cid tail)
  | _, .objNil => some []
  | _, .objCons _ value tail => return (← blobRefs? cid value) ++ (← blobRefs? cid tail)

/-! ## Consistency with blob bytes -/

/-- The binary CIDv1 of bytes under atproto's blessed blob CID: `raw`, SHA-256, 32 bytes. -/
def rawSha256Cid (bytes : List UInt8) : List UInt8 :=
  [0x01, 0x55, 0x12, 0x20] ++ Crypto.SHA256.digest bytes

/-- The reference's CID and size agree with these bytes. Its MIME type is not checked. -/
def BlobRef.describes {Link : Type} (cid : CidCodec Link) (blob : BlobRef Link) (bytes : List UInt8) : Bool :=
  cid.bytes blob.ref == rawSha256Cid bytes && blob.size.toInt == (bytes.length : Int)

/-- The DASL blob reference for bytes and a MIME type, or `none` for an empty MIME type or more
than `2^63 - 1` bytes. -/
def BlobRef.ofBytes? (mimeType : String) (bytes : List UInt8) : Option (BlobRef (Cid .dasl)) := do
  let ref ← (Cid.codec .dasl).parse? (rawSha256Cid bytes)
  if bytes.length < 2 ^ 63 && mimeType != "" then
    some ⟨ref, mimeType, Int64.ofNat bytes.length⟩
  else none

/-! ## Legacy blob references -/

/-- The deprecated `{cid, mimeType}` form: a CID *string*, and no size. Read-only. -/
structure LegacyBlobRef (Link : Type) where
  cid : Link
  mimeType : String
  deriving DecidableEq

/-- Read the legacy form: exactly the keys `cid` and `mimeType`, a CID string the codec reads
(base32, `b` prefix), and a nonempty MIME type. Other legacy CID strings are not supported; the
spec permits partial support. -/
def LegacyBlobRef.ofModel? {Link : Type} (cid : CidCodec Link) :
    OrderedATProto Link → Option (LegacyBlobRef Link)
  | .map entries =>
    if decide entries.keys.Nodup && entries.keys.length == 2 then
      match member? "cid" entries, member? "mimeType" entries with
      | some (.scalar (.data (.string text))), some (.scalar (.data (.string mimeType))) =>
        if mimeType != "" then (fun link => ⟨link, mimeType⟩) <$> cid.read? text else none
      | _, _ => none
    else none
  | _ => none

end Silmaril.Formats.Atproto
