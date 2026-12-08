module

public import Silmaril.Formats.Cbor.Drisl.Model.Defs

/-!
# CARv1 archives

The byte layer of CAR ("Content-Addressable aRchives"), following the DASL CAR specification
(`dasl-car`, https://dasl.ing/car.html, last updated 2026-02-11, status Stable) and the IPLD
CARv1 specification it was derived from (`carv1`). Both are pinned in `references.bib`.

```
|--- Header --| |------------------- Body -------------------|
[ int | DRISL ] [ int | CID | data ] [ int | CID | data ] …
```

## Lengths

Every length prefix is a multiformats unsigned varint (`unsigned-varint`): LEB128 with the
shortest encoding, and "Implementations MUST restrict the size of the varint to a max of 9
bytes (63 bits)". `readVarint` reads at most `varintBytes = 9` bytes and rejects overlong
encodings; `writeVarint` is only used for lengths below `varintBound = 2 ^ 63`, which the
renderer checks.

## Header: links are tag 42, metadata is kept

The header is a DRISL (DAG-CBOR in IPLD CARv1) map. DASL CAR describes it as "a near-arbitrary
DRISL object that is to be treated as metadata" with two required entries:

* `version`, an integer `1`;
* `roots`, an array that "must be an array of CIDs encoded using tag 42". On the wire a root is
  `.tag 42 (.bytes (0x00 :: cid))`: DRISL's link encoding, a byte string holding the null byte
  then the binary CID. An ordinary byte string is *not* a link and is rejected, as is a tag-42
  payload without the leading `0x00`.

Every other entry is retained in `Header.extra` (DASL: "it is recommended that they make the
entire metadata object available"), and `Header.metadata` is the full map. The renderer sorts
the entries in DRISL key order, so a header with `extra = []` renders exactly the two-entry IPLD
CARv1 header. Interpreting the metadata (for example as MASL) is a separate adapter over
`Header.extra`; this module does not depend on one.

## Sections: bare CIDs

A section is `varint length`, then a CID *without* the tag-42 envelope or the `0x00` prefix,
then the block bytes. The root encoding and the section encoding of the same CID therefore
differ; `Format.cid` parses the bare binary CID in both places and only the header adds the
envelope. How the CID is split from the block is a `Format` parameter: DASL CIDs always have 36
bytes, and the generic `Format.ofCodec` takes the shortest prefix the codec accepts.

## Three distinct checks

* Parsing (`parse?`) checks the framing, the header and that each section starts with a CID the
  codec accepts. It does **not** check digests: a parsed file may contain blocks whose bytes do
  not hash to their CID.
* Lookup-time filtering (`File.checkedIndex verify`) returns a block only if `verify cid bytes`
  holds for the block found; other blocks are never inspected. `IndexVerified` is its guarantee.
* Whole-file checks are separate predicates: `File.blocksVerified` (every block matches its CID)
  and `File.rootsPresent` (every stated root names a block in the body, which DASL CAR suggests
  checking "via a warning (at end of processing) or a dedicated validator").

CARv2, index or pragma sections, CIDv0 section CIDs and streaming IO are outside this slice.
-/

@[expose] public section

namespace Silmaril.Formats.Car

open Silmaril.Formats.Cbor
open Silmaril.Formats.Cbor.Drisl

abbrev Bytes := List UInt8

/-- A partial map from links to contents. Definitionally `Silmaril.Containers.Cas.Store Link C`;
it is restated here because the `Formats` region does not import `Containers`. -/
abbrev Store (Link C : Type) : Type := Link → Option C

def rootsKey : Bytes := "roots".toUTF8.data.toList
def versionKey : Bytes := "version".toUTF8.data.toList

/-! ## Unsigned varints (multiformats, at most nine bytes) -/

/-- The multiformats practical maximum length of a varint, in bytes. -/
def varintBytes : Nat := 9
/-- Every value a nine-byte varint can carry is below this bound. -/
def varintBound : Nat := 2 ^ 63

/-- Read one minimally encoded unsigned varint of at most `fuel` bytes. -/
def readVarint : Nat → Bytes → Option (Nat × Bytes)
  | 0, _ => none
  | fuel + 1, byte :: rest =>
    if byte.toNat < 128 then some (byte.toNat, rest)
    else do
      let (tail, remaining) ← readVarint fuel rest
      if tail = 0 then none else some (byte.toNat % 128 + 128 * tail, remaining)
  | _, [] => none

def writeVarint (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (128 + n % 128) :: writeVarint (n / 128)
decreasing_by omega

/-- A length prefix: a varint of at most `varintBytes` bytes. -/
def readLength? (bytes : Bytes) : Option (Nat × Bytes) := readVarint varintBytes bytes

/-- Prefix a chunk with its length, if the length is below `varintBound`. -/
def framed? (chunk : Bytes) : Option Bytes :=
  if chunk.length < varintBound then some (writeVarint chunk.length ++ chunk) else none

/-! ## Formats -/

/-- What a CAR reader is parameterised by. -/
structure Format (Link : Type) where
  /-- Binary CIDs, as they appear in a section and inside a root's tag-42 envelope. -/
  cid : CidCodec Link
  /-- Profile check on the decoded header value (DRISL or DAG-CBOR rules). The shape checks for
  `roots` and `version` are made separately by `Header.ofValue?`. -/
  headerOk : Value → Bool
  /-- Split a section into its bare CID and the block bytes. -/
  splitCid? : Bytes → Option (Link × Bytes)

/-- The shortest prefix the codec accepts, and the rest. -/
def splitShortestCid? {Link : Type} (codec : CidCodec Link) (segment : Bytes) :
    Option (Link × Bytes) :=
  let rec go (acc rest : Bytes) : Option (Link × Bytes) :=
    match rest with
    | [] => none
    | byte :: tail =>
      let candidate := acc ++ [byte]
      match codec.parse? candidate with
      | some cid => some (cid, tail)
      | none => go candidate tail
  go [] segment

/-- A codec with structural canonical-map checks (sorted, distinct keys at every level) and
shortest-prefix section CIDs. Profiles with stronger header rules, such as DASL, supply
their own `headerOk`. -/
def Format.ofCodec {Link : Type} (codec : CidCodec Link) : Format Link :=
  ⟨codec, canonicalMaps, splitShortestCid? codec⟩

/-! ## Header -/

structure Header (Link : Type) where
  roots : List Link
  /-- Every header entry other than `roots` and `version`. -/
  extra : List (Value × Value) := []
  deriving Repr

/-- Whether a value is the text string with these bytes. -/
def isKey (key : Bytes) : Value → Bool
  | .text bytes => bytes == key
  | _ => false

/-- A root on the wire: tag 42 around `0x00` and the binary CID. -/
def linkValue {Link : Type} (codec : CidCodec Link) (link : Link) : Value :=
  .tag 42 (.bytes (0x00 :: codec.bytes link))

/-- A root read back: only tag 42 around `0x00 :: cid`. -/
def link? {Link : Type} (codec : CidCodec Link) : Value → Option Link
  | .tag 42 (.bytes (0x00 :: bytes)) => codec.parse? bytes
  | _ => none

def roots? {Link : Type} (codec : CidCodec Link) : Value → Option (List Link)
  | .array values => values.mapM (link? codec)
  | _ => none

/-- The value of the entry with this key (the first one; canonical maps have no duplicates). -/
def entry? (key : Bytes) (entries : List (Value × Value)) : Option Value :=
  (entries.find? fun entry => isKey key entry.1).map (·.2)

/-- The `roots` and `version` entries, shape-checked; everything else becomes `extra`. -/
def Header.ofValue? {Link : Type} (codec : CidCodec Link) : Value → Option (Header Link)
  | .map entries => do
    let .uint 1 ← entry? versionKey entries | none
    let roots ← roots? codec (← entry? rootsKey entries)
    some ⟨roots, entries.filter fun entry => !(isKey rootsKey entry.1 || isKey versionKey entry.1)⟩
  | _ => none

/-- The full header map, in DRISL key order (bytewise order of the key encodings). -/
def Header.metadata {Link : Type} (codec : CidCodec Link) (header : Header Link) :
    List (Value × Value) :=
  ((.text rootsKey, .array (header.roots.map (linkValue codec))) :: (.text versionKey, .uint 1) ::
    header.extra).mergeSort fun left right => !lexLt right.1.encode left.1.encode

def Header.value {Link : Type} (codec : CidCodec Link) (header : Header Link) : Value :=
  .map (header.metadata codec)

/-- Exact canonical bytes, the profile check, and the required entries. -/
def Header.parse? {Link : Type} (format : Format Link) (bytes : Bytes) : Option (Header Link) := do
  let value ← Cbor.decode bytes
  if value.encode = bytes ∧ format.headerOk value = true then Header.ofValue? format.cid value
  else none

/-- Render, then require the bytes to parse. Fails on `extra` entries that duplicate `roots`
or `version`, values the profile rejects, or CIDs the codec does not read back. -/
def Header.render? {Link : Type} (format : Format Link) (header : Header Link) : Option Bytes :=
  let bytes := (header.value format.cid).encode
  if (Header.parse? format bytes).isSome then some bytes else none

/-! ## Files -/

structure Block (Link : Type) where
  cid : Link
  bytes : Bytes
  deriving Repr

structure File (Link : Type) where
  header : Header Link
  blocks : List (Block Link)
  deriving Repr

def parseBlocksFuel {Link : Type} (format : Format Link) :
    Nat → Bytes → Option (List (Block Link))
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, bytes => do
    let (length, remaining) ← readLength? bytes
    if length = 0 || length > remaining.length then none else
    let (cid, block) ← format.splitCid? (remaining.take length)
    let blocks ← parseBlocksFuel format fuel (remaining.drop length)
    some ({cid := cid, bytes := block} :: blocks)

def parseBlocks? {Link : Type} (format : Format Link) (bytes : Bytes) :
    Option (List (Block Link)) := parseBlocksFuel format (bytes.length + 1) bytes

/-- Parse framing, header and section CIDs. Digests are not checked. -/
def parse? {Link : Type} (format : Format Link) (bytes : Bytes) : Option (File Link) := do
  let (headerLength, remaining) ← readLength? bytes
  if headerLength = 0 || headerLength > remaining.length then none else
  let header ← Header.parse? format (remaining.take headerLength)
  some ⟨header, ← parseBlocks? format (remaining.drop headerLength)⟩

def renderBlock? {Link : Type} (format : Format Link) (block : Block Link) : Option Bytes :=
  framed? (format.cid.bytes block.cid ++ block.bytes)

/-- Render, then require the bytes to parse back to as many blocks. -/
def render? {Link : Type} (format : Format Link) (file : File Link) : Option Bytes := do
  let header ← framed? (← file.header.render? format)
  let blocks ← file.blocks.mapM (renderBlock? format)
  let bytes := header ++ blocks.flatten
  match parse? format bytes with
  | some parsed => if parsed.blocks.length = file.blocks.length then some bytes else none
  | none => none

/-! ## Indexes, lookup-time checks and whole-file checks -/

/-- The unverified index: the first block with this CID, whatever its bytes. -/
def File.index {Link : Type} [BEq Link] (file : File Link) : Store Link Bytes :=
  fun cid => (file.blocks.find? (·.cid == cid)).map (·.bytes)

structure Decoder (Link α : Type) where
  parse? : Link → Bytes → Option α

def File.decode? {Link α : Type} [BEq Link] (file : File Link) (decoder : Decoder Link α)
    (cid : Link) : Option α := (file.index cid).bind (decoder.parse? cid)

def File.decodedIndex {Link α : Type} [BEq Link] (file : File Link) (decoder : Decoder Link α) :
    Store Link α := fun cid => file.decode? decoder cid

/-- Lookup-time filtering: the block found is returned only if it verifies. -/
def File.checkedIndex {Link : Type} [BEq Link] (verify : Link → Bytes → Bool) (file : File Link) :
    Store Link Bytes := fun cid => match file.index cid with
    | some bytes => if verify cid bytes then some bytes else none
    | none => none

def File.checkedDecodedIndex {Link α : Type} [BEq Link] (verify : Link → Bytes → Bool)
    (file : File Link) (decoder : Decoder Link α) : Store Link α :=
  fun cid => (file.checkedIndex verify cid).bind (decoder.parse? cid)

def IndexVerified {Link : Type} (verify : Link → Bytes → Bool) (store : Store Link Bytes) : Prop :=
  ∀ cid bytes, store cid = some bytes → verify cid bytes = true

/-- Whole-file verification: every block matches its CID. -/
def File.blocksVerified {Link : Type} (verify : Link → Bytes → Bool) (file : File Link) : Bool :=
  file.blocks.all fun block => verify block.cid block.bytes

/-- Root presence, a validator separate from parsing: every stated root names a block. -/
def File.rootsPresent {Link : Type} [BEq Link] (file : File Link) : Bool :=
  file.header.roots.all fun root => file.blocks.any (·.cid == root)

end Silmaril.Formats.Car

end
