module

public import Silmaril.Containers.Cas.Defs
public import Silmaril.Formats.Cbor.Drisl.Cid.Defs

/-!
# CARv1 archives

This is the small, byte-oriented part of the CARv1 format ([IPLD CARv1 specification](https://ipld.io/specs/transport/car/carv1/), retrieved 2026-12-07, SHA-256 `c2a9716dc971446bebaf29e5d5cbf71ff46fe465fbcba84035f0a5ac3910d0e8`). A file consists of a DAG-CBOR
header followed by length-delimited sections. Each section contains one CID and its block
bytes. The parser is parameterised by a CID codec, so a caller chooses whether `any`, DASL,
or BDASL CIDs are accepted.

`index` is intentionally an unverified content-addressed index. A CAR section can name a CID
whose digest does not match its block, so callers must use `checkedIndex` with a digest predicate
before treating the index as verified. Block decoding is also caller supplied. Lexicon and
CARv2/index/pragma support remain outside this first slice.

The header follows the CARv1 DAG-CBOR schema with `roots` (an array of byte-string CIDs) and
`version` equal to `1`. Header and section lengths use unsigned LEB128, with shortest encodings.
-/

@[expose] public section

namespace Silmaril.Formats.Car

open Silmaril.Containers
open Silmaril.Formats.Cbor
open Silmaril.Formats.Cbor.Drisl

abbrev Bytes := List UInt8

def rootsKey : List UInt8 := "roots".toUTF8.data.toList
def versionKey : List UInt8 := "version".toUTF8.data.toList

/-! ## Unsigned LEB128 -/

def readVarint : Nat → Bytes → Option (Nat × Bytes)
  | 0, _ => none
  | fuel + 1, byte :: rest =>
    if byte.toNat < 128 then some (byte.toNat, rest)
    else do
      let (tail, remaining) ← readVarint fuel rest
      if tail = 0 then none else some (byte.toNat % 128 + 128 * tail, remaining)
  | _, [] => none

def writeVarint : Nat → Bytes
  | n => if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat (128 + n % 128) :: writeVarint (n / 128)

structure Header (Link : Type) where
  roots : List Link
  deriving Repr

def Header.value {Link : Type} (codec : Drisl.CidCodec Link) (header : Header Link) : Value :=
  .map [
    (.text rootsKey, .array (header.roots.map fun root => .bytes (codec.bytes root))),
    (.text versionKey, .uint 1)]

def Header.render? {Link : Type} (codec : Drisl.CidCodec Link) (header : Header Link) : Option Bytes :=
  if header.roots.all (fun root => (codec.bytes root).length < 2 ^ 64) then
    some (Header.value codec header).encode
  else none

def roots? {Link : Type} (codec : Drisl.CidCodec Link) : Value → Option (List Link)
  | .array values => values.mapM fun value => match value with
    | .bytes bytes => codec.parse? bytes
    | _ => none
  | _ => none

def Header.parse? {Link : Type} (codec : Drisl.CidCodec Link) (bytes : Bytes) : Option (Header Link) := do
  let value ← Cbor.decode bytes
  let .map [(.text rootsKey', roots), (.text versionKey', .uint 1)] := value | none
  if rootsKey' ≠ rootsKey || versionKey' ≠ versionKey || value.encode ≠ bytes then none else
  some ⟨← roots? codec roots⟩

structure Block (Link : Type) where
  cid : Link
  bytes : Bytes
  deriving Repr

structure File (Link : Type) where
  header : Header Link
  blocks : List (Block Link)
  deriving Repr

def splitCid? {Link : Type} (codec : Drisl.CidCodec Link) (segment : Bytes) : Option (Link × Bytes) :=
  let rec go (acc rest : Bytes) : Option (Link × Bytes) :=
    match rest with
    | [] => none
    | byte :: tail =>
      let candidate := acc ++ [byte]
      match codec.parse? candidate with
      | some cid => some (cid, tail)
      | none => go candidate tail
  go [] segment

def parseBlocksFuel {Link : Type} (codec : Drisl.CidCodec Link) : Nat → Bytes → Option (List (Block Link))
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, bytes => do
    let (length, remaining) ← readVarint 10 bytes
    if length = 0 || length > remaining.length then none else
    let segment := remaining.take length
    let tail := remaining.drop length
    let (cid, block) ← splitCid? codec segment
    let blocks ← parseBlocksFuel codec fuel tail
    some ({cid := cid, bytes := block} :: blocks)

def parseBlocks? {Link : Type} (codec : Drisl.CidCodec Link) (bytes : Bytes) :
    Option (List (Block Link)) := parseBlocksFuel codec (bytes.length + 1) bytes

def parse? {Link : Type} (codec : Drisl.CidCodec Link) (bytes : Bytes) : Option (File Link) := do
  let (headerLength, remaining) ← readVarint 10 bytes
  if headerLength = 0 || headerLength > remaining.length then none else
  let headerBytes := remaining.take headerLength
  let body := remaining.drop headerLength
  let header ← Header.parse? codec headerBytes
  some ⟨header, ← parseBlocks? codec body⟩

def renderBlock {Link : Type} (codec : Drisl.CidCodec Link) (block : Block Link) : Bytes :=
  let segment := codec.bytes block.cid ++ block.bytes
  writeVarint segment.length ++ segment

def render? {Link : Type} (codec : Drisl.CidCodec Link) (file : File Link) : Option Bytes := do
  let header ← file.header.render? codec
  pure (writeVarint header.length ++ header ++ file.blocks.flatMap (renderBlock codec))

/-! ## Indexes and typed views -/

def File.index {Link : Type} [BEq Link] (file : File Link) : Cas.Store Link Bytes :=
  fun cid => (file.blocks.find? (·.cid == cid)).map (·.bytes)

structure Decoder (Link α : Type) where
  parse? : Link → Bytes → Option α

def File.decode? {Link α : Type} [BEq Link] (file : File Link) (decoder : Decoder Link α)
    (cid : Link) : Option α := (file.index cid).bind (decoder.parse? cid)

def File.decodedIndex {Link α : Type} [BEq Link] (file : File Link) (decoder : Decoder Link α) :
    Cas.Store Link α := fun cid => file.decode? decoder cid

def File.checkedIndex {Link : Type} [BEq Link] (verify : Link → Bytes → Bool) (file : File Link) :
    Cas.Store Link Bytes := fun cid => match file.index cid with
    | some bytes => if verify cid bytes then some bytes else none
    | none => none

def File.checkedDecodedIndex {Link α : Type} [BEq Link] (verify : Link → Bytes → Bool) (file : File Link)
    (decoder : Decoder Link α) : Cas.Store Link α :=
  fun cid => (file.checkedIndex verify cid).bind (decoder.parse? cid)

def IndexVerified {Link : Type} (verify : Link → Bytes → Bool)
    (store : Cas.Store Link Bytes) : Prop :=
  ∀ cid bytes, store cid = some bytes → verify cid bytes = true

end Silmaril.Formats.Car

end
