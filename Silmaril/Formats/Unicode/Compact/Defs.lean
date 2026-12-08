module

public import Silmaril.Formats.Unicode.UTF16.Defs

/-!
# Compact strings: Latin-1 or UTF-16 with a tagged length

The `latin1+utf16` string encoding of the WebAssembly Component Model Canonical ABI stores a
string either as Latin-1 bytes (one byte per character, `U+0000..U+00FF`) or as UTF-16LE code
units, and records which one in the most significant bit of the code-unit count (`utf16_tag`).
This module is the encoding-level part, independent of Wasm memory; the bridge to the
Canonical ABI transcription (`Silmaril.Wasm.Component.Reference.ABI.String.Defs`, revision
`a25fc0b`) is `Silmaril.Wasm.Component.Reference.ABI.String.Unicode.Thms`.

* `CompactString`: the payload, `latin1 bytes` or `utf16 units`.
* `decode?`: its scalar values. Latin-1 is total (byte `b` is `U+00bb`); the UTF-16 payload is
  decoded **strictly** (a lone surrogate fails, as Python's strict `'utf-16-le'` codec traps in
  the reference). Canonical ABI strings are therefore scalar-value strings, not WTF-16.
* `encode`: the canonical choice: Latin-1 when every scalar value is below `U+0100`, UTF-16
  otherwise. `Canonical`: Latin-1, or UTF-16 with some code unit `≥ 0100`. Every scalar
  string has exactly one canonical representation (`Silmaril.Formats.Unicode.Compact.Thms`);
  a non-canonical UTF-16 payload of Latin-1 text (for example `utf16 [0x0041]`) still decodes,
  so decoding alone does not determine the representation.
* Tag and length, for a tag bit `2 ^ k`: `taggedLength k` is the byte count for Latin-1 and
  `units ||| 2 ^ k` for UTF-16; `isTagged k`, `untag k` and `payloadLength k` read it back
  (`payloadLength` is the number of payload bytes: the count for Latin-1, twice the untagged
  count for UTF-16). `payload` is the payload bytes (UTF-16 is little-endian) and
  `ofPayload? k` reads a payload back from its tagged length.

References (`references.bib`): `component-model-canonical-abi` (`CanonicalABI.md` and
`definitions.py` at `a25fc0b`: `load_string_from_range`, `store_string_to_latin1_or_utf16`,
`store_probably_utf16_to_latin1_or_utf16`, `utf16_tag`).
-/

@[expose] public section

namespace Silmaril.Formats.Unicode

/-- A compact string payload: Latin-1 bytes or UTF-16 code units. -/
inductive CompactString where
  | latin1 (bytes : List UInt8)
  | utf16 (units : List UInt16)
  deriving DecidableEq, Repr

namespace CompactString

/-- The scalar values of Latin-1 bytes (ISO/IEC 8859-1 as the first 256 code points). -/
def latin1Chars (bs : List UInt8) : List Char := bs.map fun b => Char.ofNat b.toNat

/-- The scalar values of a compact string; the UTF-16 payload is decoded strictly. -/
def decode? : CompactString → Option (List Char)
  | .latin1 bs => some (latin1Chars bs)
  | .utf16 us => UTF16.decode? us

/-- Every scalar value is below `U+0100`. -/
def IsLatin1 (cs : List Char) : Prop := ∀ c ∈ cs, c.toNat < 0x100

instance (cs : List Char) : Decidable (IsLatin1 cs) := by unfold IsLatin1; infer_instance

/-- The canonical compact representation: Latin-1 if possible, UTF-16 otherwise. -/
def encode (cs : List Char) : CompactString :=
  if IsLatin1 cs then .latin1 (cs.map fun c => UInt8.ofNat c.toNat)
  else .utf16 (UTF16.encodeChars cs)

/-- A representation is canonical: Latin-1, or UTF-16 that could not have been Latin-1 (some
code unit is at least `0100`). -/
def Canonical : CompactString → Prop
  | .latin1 _ => True
  | .utf16 us => ∃ u ∈ us, 0x100 ≤ u.toNat

/-! ## Tag and length -/

/-- The UTF-16 tag bit `2 ^ k` (`utf16_tag`: `k = 31` for 32-bit memories, `63` for 64-bit). -/
def tag (k : Nat) : Nat := 2 ^ k

/-- The code-unit count is below the tag bit, so tagging is reversible. -/
def Fits (k : Nat) : CompactString → Prop
  | .latin1 bs => bs.length < tag k
  | .utf16 us => us.length < tag k

/-- The stored, possibly tagged, code-unit count. -/
def taggedLength (k : Nat) : CompactString → Nat
  | .latin1 bs => bs.length
  | .utf16 us => us.length ||| tag k

/-- The tag bit is set. -/
def isTagged (k n : Nat) : Bool := n &&& tag k != 0

/-- Clear the tag bit (used when it is set). -/
def untag (k n : Nat) : Nat := n ^^^ tag k

/-- The number of payload bytes named by a tagged length. -/
def payloadLength (k n : Nat) : Nat := if isTagged k n then 2 * untag k n else n

/-- The payload bytes; UTF-16 is little-endian. -/
def payload : CompactString → List UInt8
  | .latin1 bs => bs
  | .utf16 us => Silmaril.Formats.Utf16.serialize .little us

/-- Read a payload back, given its tagged length and its bytes. -/
def ofPayload? (k n : Nat) (bytes : List UInt8) : Option CompactString :=
  if bytes.length ≠ payloadLength k n then none
  else if isTagged k n then (Silmaril.Formats.Utf16.units .little bytes).map .utf16
  else some (.latin1 bytes)

end CompactString

end Silmaril.Formats.Unicode

end
