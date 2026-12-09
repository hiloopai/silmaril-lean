module

public import Silmaril.Formats.Car.Defs
public import Silmaril.Formats.Dasl.Wire.Profile.Defs
public import Silmaril.Crypto.SHA256.Defs

/-! # DASL CAR

DASL CAR (`dasl-car`, https://dasl.ing/car.html, last updated 2026-02-11) fixed to the generic
CAR layer of `Silmaril.Formats.Car`:

* **Header.** Exact canonical DRISL under `Profile.drislExactCid` (DASL CIDs in tag 42, floats
  allowed, integers up to the CBOR 64-bit argument range), a map with `version` equal to `1` and
  `roots` an array of tag-42 DASL CIDs. Every other entry is kept (`metadata`, `extra`).
* **Sections.** "a DASL CID … which is always 36 bytes long", bare (no tag, no `0x00`); a section
  shorter than 36 bytes is rejected, and a 36-byte section has an empty block.
* **Verification.** `sha256Verify` checks the CID's SHA-256 digest against the block bytes.
  `checkedIndex` applies it at lookup time only; `blocksVerified` checks every block and
  `rootsPresent` checks that every root names a block. DASL CAR asks implementations to verify
  ("it may delegate verification to other components"), so `parseVerified?` is the reader that
  does all three. No cryptographic collision theorem is claimed.

## Metadata adapter boundary

`metadata` returns the whole header map as DRISL values and `File.header.extra` the entries
besides `roots` and `version`. DASL recommends using that space for MASL. A MASL (or ATProto)
reading of it belongs in an adapter that imports this module and interprets `extra`; this module
does not import one, and `render?` re-emits `extra` unchanged in canonical key order.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.Car

open Silmaril.Formats.Car
open Silmaril.Formats.Cbor

abbrev Cid := Silmaril.Formats.Cbor.Drisl.Cid .dasl
abbrev Bytes := List UInt8
abbrev Header := Silmaril.Formats.Car.Header Cid
abbrev File := Silmaril.Formats.Car.File Cid
abbrev Block := Silmaril.Formats.Car.Block Cid
abbrev Store := Silmaril.Formats.Car.Store Cid Bytes

def codec : Silmaril.Formats.Cbor.Drisl.CidCodec Cid :=
  Silmaril.Formats.Cbor.Drisl.Cid.codec .dasl

/-- The length of every DASL CID: version, codec, hash code, digest length, 32 digest bytes. -/
def cidLength : Nat := 36

def splitCid? (segment : Bytes) : Option (Cid × Bytes) :=
  if segment.length < cidLength then none
  else (codec.parse? (segment.take cidLength)).map (·, segment.drop cidLength)

def headerProfile : Silmaril.Formats.Cbor.Drisl.Profile :=
  Silmaril.Formats.Cbor.Drisl.Profile.drislExactCid

def format : Format Cid := ⟨codec, Silmaril.Formats.Cbor.Drisl.ok headerProfile, splitCid?⟩

/-- Parse framing, the DRISL header and section CIDs. Digests and roots are not checked. -/
def parse? (bytes : Bytes) : Option File := Silmaril.Formats.Car.parse? format bytes

def render? (file : File) : Option Bytes := Silmaril.Formats.Car.render? format file

/-- The full header map, `roots` and `version` included. -/
def metadata (file : File) : List (Cbor.Value × Cbor.Value) := file.header.metadata codec

def digest (cid : Cid) : Option Bytes :=
  match cid.val with
  | 0x01 :: _ :: 0x12 :: 0x20 :: digest => some digest
  | _ => none

def sha256Verify (cid : Cid) (bytes : Bytes) : Bool :=
  match digest cid with
  | some expected => expected.length = 32 && Silmaril.Crypto.sha256 bytes == expected
  | none => false

/-- Lookup-time filtering by SHA-256. -/
def checkedIndex (file : File) : Store := file.checkedIndex sha256Verify

/-- Parse, then filter at lookup time. Blocks that are never looked up are never hashed. -/
def parseChecked? (bytes : Bytes) : Option Store := do
  let file ← parse? bytes
  pure (checkedIndex file)

def blocksVerified (file : File) : Bool := file.blocksVerified sha256Verify

def rootsPresent (file : File) : Bool := file.rootsPresent

/-- Parse and check the whole file: every block matches its CID and every root is present. -/
def parseVerified? (bytes : Bytes) : Option File := do
  let file ← parse? bytes
  if blocksVerified file && rootsPresent file then some file else none

end Silmaril.Formats.Dasl.Car

end
