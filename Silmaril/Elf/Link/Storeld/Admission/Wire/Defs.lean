module

public import Silmaril.Elf.Link.Storeld.Format.Defs
public import Silmaril.Formats.Mtc.Defs

/-!
# Admission leaves: shared wire fields

Both admission planes log fixed-width binary leaves: an eight-byte ASCII tag, then 32-byte
digests and big-endian `uint64` integers (`Mtc.putU64`). The tags differ in their first byte,
so a Kairos leaf is never a Chronos leaf (`Admission.kairos_ne_chronos_bytes`).

A STORELD digest (`Storeld.Digest`, a `BitVec 256` read little-endian from the 32 SHA-256
bytes) goes on the wire as those 32 bytes (`Mtc.Digest.ofBitVecLE`).
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission

open Silmaril.Formats

/-- Why a check refused, or `none` if it accepted: results whose certificate types differ
compare by `refusal`. -/
def refusal {ε α : Type} : Except ε α → Option ε
  | .error e => some e
  | .ok _ => none

namespace Wire

/-- `"KAIROS1\0"`. -/
def kairosTag : Mtc.Bytes := [0x4b, 0x41, 0x49, 0x52, 0x4f, 0x53, 0x31, 0x00]

/-- `"CHRONOS1"`. -/
def chronosTag : Mtc.Bytes := [0x43, 0x48, 0x52, 0x4f, 0x4e, 0x4f, 0x53, 0x31]

/-- A STORELD digest's 32 bytes, in SHA-256 output order. -/
def putRoot (root : Storeld.Digest) : Mtc.Bytes := (Mtc.Digest.ofBitVecLE root).toList

def getRoot (bytes : Mtc.Bytes) : Storeld.Digest := (Mtc.Digest.ofBytes bytes).toBitVecLE

/-- A big-endian `uint64`. -/
def getU64 (bytes : Mtc.Bytes) : Nat := Mtc.leNat bytes.reverse

/-- The `width` bytes at offset `start`. -/
def field (bytes : Mtc.Bytes) (start width : Nat) : Mtc.Bytes := (bytes.drop start).take width

end Wire

end Silmaril.Elf.Link.Storeld.Admission
