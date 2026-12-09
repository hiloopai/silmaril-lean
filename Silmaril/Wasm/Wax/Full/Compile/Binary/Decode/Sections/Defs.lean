module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Defs

@[expose] public section

/-! # Section framing of a Wax target binary

The first layer of the module decoder. It turns the bytes of a binary module into its
header and a list of framed sections: an id byte, a `u32` size and that many payload
bytes. Nothing inside a payload is read here, and no section id is interpreted, so the
layer is the same for every section the module writer (`Binary.output`) emits: known
sections, custom sections and sections it does not know.

The layer works on `List UInt8` so that `Sections.Thms` can state and prove the readback
law for the writer's framing: a concatenation of `frame`s splits back into exactly those
sections, and the writer's `sect` produces a `frame`.

Errors are `Decode.Error`s with the module offset where they were detected:
* a magic number or version other than `\0asm` and 1 (`badMagic`, `badVersion`);
* a section size that is truncated, longer than five bytes, or above `2 ^ 32 - 1`
  (`unexpectedEnd`, `lebTooLong 32`, `lebOutOfRange 32`);
* a payload that runs past the end of the module (`sectionOverrun`).
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

/-- Unsigned LEB128 of at most `k` bytes at the front of a byte list: its value and the
bytes after it. `none` if the list ends first or the `k`-th byte still continues. -/
def uleb? : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, b :: bs =>
    if b.toNat < 128 then some (b.toNat, bs)
    else (uleb? k bs).map fun (v, r) => (b.toNat % 128 + 128 * v, r)

/-- Why `uleb? k bs` failed: the first `k` bytes all continue (`lebTooLong`), or the
list ends before a terminating byte (`unexpectedEnd`). -/
def ulebFailure (k bits : Nat) (bs : List UInt8) (what : String) : ErrorKind :=
  if bs.length ≥ k ∧ (bs.take k).all (·.toNat ≥ 128) then .lebTooLong bits
  else .unexpectedEnd what

/-- A framed section: its id byte, the module offset of that byte, the offset of its
payload, and the payload. -/
structure RawSection where
  id : Nat
  offset : Nat
  payloadOffset : Nat
  payload : List UInt8
  deriving Repr, DecidableEq, Inhabited

/-- The bytes of a section with id `id` and payload `p`, as the writer's `sect` lays
them out. -/
def frame (s : Nat × List UInt8) : List UInt8 :=
  s.1.toUInt8 :: uleb s.2.length ++ s.2

/-- Split `bs`, which starts at module offset `off`, into framed sections. `fuel` bounds
the number of sections; `bs.length` is always enough. -/
def splitSections : Nat → Nat → List UInt8 → Except Error (List RawSection)
  | _, _, [] => .ok []
  | 0, off, _ :: _ => .error ⟨off, .outOfFuel⟩
  | fuel + 1, off, id :: bs =>
    match uleb? 5 bs with
    | none => .error ⟨off + 1, ulebFailure 5 32 bs "section size"⟩
    | some (n, r) =>
      let p := off + 1 + (bs.length - r.length)
      if n ≥ 2 ^ 32 then .error ⟨off + 1, .lebOutOfRange 32⟩
      else if r.length < n then .error ⟨p, .sectionOverrun id.toNat n r.length⟩
      else
        match splitSections fuel (p + n) (r.drop n) with
        | .ok ss => .ok (⟨id.toNat, off, p, r.take n⟩ :: ss)
        | .error e => .error e

/-- The module header: `\0asm` and version 1. -/
def header : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- Check the header and split the rest of the module into framed sections. -/
def splitModule (bs : List UInt8) : Except Error (List RawSection) :=
  if bs.length < 8 ∧ bs.isPrefixOf header then .error ⟨bs.length, .unexpectedEnd "module header"⟩
  else if bs.take 4 != header.take 4 then .error ⟨0, .badMagic⟩
  else if bs.length < 8 then .error ⟨bs.length, .unexpectedEnd "module header"⟩
  else if (bs.drop 4).take 4 != header.drop 4 then .error ⟨4, .badVersion⟩
  else splitSections (bs.length - 8) 8 (bs.drop 8)

end Silmaril.Wasm.Wax.Full.Binary.Decode
