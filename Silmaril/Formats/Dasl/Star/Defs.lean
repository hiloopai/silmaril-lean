module

public import Silmaril.Formats.Car.Defs
public import Silmaril.Formats.Cbor.Drisl.Defs

/-!
# STAR — STreaming ARchives

The byte format of DASL STAR (`dasl-star`, https://dasl.ing/star.html), pinned to the
`dasl.ing/dasl.ing` source `star.html` at commit `c0f107f53b23570e1d99261472fabae1dbc06148`
(git blob `4dad09f2de0c9a0e0d9014542bd8e27408d67536`, SHA-256
`1dc8fe49f7eaa2c4775f7a5d5623e8bb8dea7b6e0bb833673bbf30c9c124c32f`). The specification marks
itself "Not stable yet!"; this module follows that revision only.

```
|------ header ------| |--------- data pairs ---------| | end |
[ magic | len | meta ] [ 1 | len | key | len | val ] *  [  0  ]
```

* **Magic.** `2A 6C 01 00` (`magic`): ASCII `*l`, version `1`, and a null byte.
* **Lengths.** Every length prefix is a multiformats unsigned varint (`unsigned-varint`) that is
  minimal and at most nine bytes. This is `Car.readLength?` / `Car.framed?`, shared with CAR.
* **Metadata.** A DRISL map with exactly the size of its length prefix, whose `$type` entry is a
  text string (`metadataOk`). Other entries are arbitrary DRISL. The DRISL rules are those of
  `Cbor.Drisl`; the profile is a parameter, and `parse?` / `render?` fix
  `Drisl.Profile.drislExactCid` (DASL CIDs, nothing after a CID's digest), as DASL CAR does.
* **Data pairs.** After the metadata and after each pair comes a control byte: `01` (a pair
  follows: a length-prefixed key, then a length-prefixed value) or `00` (end). Nothing may follow
  the `00`. Keys and values are arbitrary bytes; empty and duplicate keys are permitted, and the
  order of pairs is kept.
* **Errors are fatal.** `parseWith?` returns either the whole archive or an `Error`; no partial
  archive is ever returned. `step?` is the streaming step, one control byte and its pair.
* **Size limits.** The format defines none. A parser may impose its own; `parseLimited?` applies
  caller-chosen `Limits` after parsing, so limits can only reject.

**Not modelled, because the specification does not define it:** the meaning of `$type` and any
Application Profile ("Application profiles: TODO" in the pinned source), including the CAR
embedding the introduction promises "see Application Profiles below for an example". STAR has
no format-level CIDs or integrity checks, so nothing here hashes or resolves links.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.Star

open Silmaril.Formats.Cbor

abbrev Bytes := List UInt8

/-- `2A 6C 01 00`: ASCII `*l` ("star lite"), the fixed version `1`, and a null byte. -/
def magic : Bytes := [0x2A, 0x6C, 0x01, 0x00]

/-- The control byte announcing a data pair. -/
def pairByte : UInt8 := 0x01
/-- The control byte ending the archive. -/
def endByte : UInt8 := 0x00

/-- The only reserved and required metadata key. -/
def typeKey : Bytes := "$type".toUTF8.data.toList

/-- Appendix: the media type. -/
def mediaType : String := "application/vnd.dasl.star"
/-- Appendix: the conventional file extension. -/
def fileExtension : String := ".star"

/-! ## Metadata -/

/-- The `$type` text of a metadata map, if its `$type` entry is a text string. -/
def typeOf? : Value → Option Bytes
  | .map entries =>
    match Car.entry? typeKey entries with
    | some (.text text) => some text
    | _ => none
  | _ => none

/-- Header metadata under a DRISL profile: an allowed DRISL value (so its map keys are sorted,
distinct text strings) that is a map whose `$type` is a text string. -/
def metadataOk (profile : Drisl.Profile) (metadata : Value) : Bool :=
  Drisl.ok profile metadata && (typeOf? metadata).isSome

/-- The profile `parse?` and `render?` use: DRISL with DASL CIDs, exact CID boundary. -/
def profile : Drisl.Profile := .drislExactCid

/-! ## Archives -/

structure Pair where
  key : Bytes
  value : Bytes
  deriving DecidableEq, Repr

structure Archive where
  /-- The header metadata as a DRISL value. -/
  metadata : Value
  /-- The data pairs, in archive order. -/
  pairs : List Pair
  deriving Repr

/-- The `$type` of an archive's metadata. -/
def Archive.type? (archive : Archive) : Option Bytes := typeOf? archive.metadata

/-- Why a byte string is not a STAR archive. Any error is fatal for the whole archive. -/
inductive Error where
  /-- The input does not start with `magic`. -/
  | badMagic
  /-- A length prefix is truncated, longer than nine bytes or not minimal. -/
  | badLength
  /-- A length prefix exceeds the bytes that remain. -/
  | truncated
  /-- The metadata is not one deterministically encoded DRISL value of the profile. -/
  | badMetadata
  /-- The metadata is not a map with a text `$type`. -/
  | missingType
  /-- The input ends where a control byte is required. -/
  | missingEnd
  /-- A control byte other than `01` or `00`. -/
  | badControl (byte : UInt8)
  /-- Bytes follow the terminating `00`. -/
  | trailingBytes
  /-- The pair loop ran out of fuel; unreachable from `parseWith?`. -/
  | exhausted
  /-- A caller-chosen limit (`parseLimited?`) is exceeded; never raised by `parseWith?`. -/
  | limitExceeded
  deriving DecidableEq, Repr

/-! ## Parsing -/

/-- A length-prefixed byte sequence and the rest of the input. -/
def readChunk? (bytes : Bytes) : Except Error (Bytes × Bytes) :=
  match Car.readLength? bytes with
  | none => .error .badLength
  | some (length, rest) =>
    if length ≤ rest.length then .ok (rest.take length, rest.drop length) else .error .truncated

/-- The metadata: exact deterministic DRISL bytes of an allowed value, then a text `$type`. -/
def parseMetadata (profile : Drisl.Profile) (bytes : Bytes) : Except Error Value :=
  match decode bytes with
  | none => .error .badMetadata
  | some value =>
    if Drisl.ok profile value && value.encode == bytes then
      if (typeOf? value).isSome then .ok value else .error .missingType
    else .error .badMetadata

/-- One streaming step: read a control byte, then either a pair (`some`) or the end (`none`). -/
def step? : Bytes → Except Error (Option (Pair × Bytes))
  | [] => .error .missingEnd
  | byte :: rest =>
    if byte = endByte then
      if rest = [] then .ok none else .error .trailingBytes
    else if byte = pairByte then
      match readChunk? rest with
      | .error error => .error error
      | .ok (key, afterKey) =>
        match readChunk? afterKey with
        | .error error => .error error
        | .ok (value, afterValue) => .ok (some (⟨key, value⟩, afterValue))
    else .error (.badControl byte)

/-- Every data pair up to and including the terminating byte, with fuel. -/
def parsePairs : Nat → Bytes → Except Error (List Pair)
  | 0, _ => .error .exhausted
  | fuel + 1, bytes =>
    match step? bytes with
    | .error error => .error error
    | .ok none => .ok []
    | .ok (some (pair, rest)) =>
      match parsePairs fuel rest with
      | .error error => .error error
      | .ok pairs => .ok (pair :: pairs)

/-- Parse a whole STAR archive under a DRISL profile. -/
def parseWith? (profile : Drisl.Profile) : Bytes → Except Error Archive
  | 0x2A :: 0x6C :: 0x01 :: 0x00 :: rest =>
    match readChunk? rest with
    | .error error => .error error
    | .ok (metadataBytes, body) =>
      match parseMetadata profile metadataBytes with
      | .error error => .error error
      | .ok metadata =>
        match parsePairs (body.length + 1) body with
        | .error error => .error error
        | .ok pairs => .ok ⟨metadata, pairs⟩
  | _ => .error .badMagic

/-- Parse a whole STAR archive (DRISL with DASL CIDs). -/
def parse? (bytes : Bytes) : Except Error Archive := parseWith? profile bytes

/-! ## Rendering -/

/-- A data pair on the wire: `01`, the framed key, the framed value. -/
def renderPair? (pair : Pair) : Option Bytes := do
  let key ← Car.framed? pair.key
  let value ← Car.framed? pair.value
  pure (pairByte :: (key ++ value))

/-- Render an archive. Fails only on metadata the profile rejects, or on a length that does not
fit a nine-byte varint (`Car.varintBound = 2 ^ 63`). -/
def renderWith? (profile : Drisl.Profile) (archive : Archive) : Option Bytes :=
  if metadataOk profile archive.metadata then do
    let header ← Car.framed? archive.metadata.encode
    let pairs ← archive.pairs.mapM renderPair?
    pure (magic ++ header ++ pairs.flatten ++ [endByte])
  else none

def render? (archive : Archive) : Option Bytes := renderWith? profile archive

/-! ## Optional parser limits -/

/-- Caller-chosen maxima, in bytes (`none`: no limit). The format defines no limits. -/
structure Limits where
  metadata : Option Nat := none
  key : Option Nat := none
  value : Option Nat := none
  deriving DecidableEq, Repr

def withinLimit (limit : Option Nat) (length : Nat) : Bool :=
  match limit with
  | none => true
  | some maximum => length ≤ maximum

def Archive.withinLimits (limits : Limits) (archive : Archive) : Bool :=
  withinLimit limits.metadata archive.metadata.encode.length &&
    archive.pairs.all fun pair =>
      withinLimit limits.key pair.key.length && withinLimit limits.value pair.value.length

/-- Parse, then reject an archive outside the limits. -/
def parseLimited? (profile : Drisl.Profile) (limits : Limits) (bytes : Bytes) :
    Except Error Archive :=
  match parseWith? profile bytes with
  | .error error => .error error
  | .ok archive => if archive.withinLimits limits then .ok archive else .error .limitExceeded

end Silmaril.Formats.Dasl.Star

end
