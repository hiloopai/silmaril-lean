module

public import Init.Data.List.Basic
public import Init.Data.Nat.Bitwise.Basic

/-! # Packed bit leaves (`Silmaril.KBits.Packed`)

A packed leaf of `w` bits is one natural number in the **octet layout** of `Silmaril.KBytes`
leaves: octets are little-endian (octet `q` is `v / 256 ^ q % 256`) and the bits of each octet
are read most significant first. Logical bit `i` is therefore bit `7 - i % 8` of octet `i / 8`,
that is `v.testBit (pos i)`. Logical offset `0` is the high bit of the first octet. A `KBytes`
leaf of `n` bytes is, unchanged, a packed leaf of `8 * n` bits.

A packed value is **canonical** for `w` bits when every other bit is zero: the low
`8 * octets w - w` bits of the final octet (the padding) and everything above octet
`octets w - 1`. `window` and `cat` return canonical values (`Silmaril.Prelude.Bits.Packed.Thms`).

Byte-aligned windows are a shift and a remainder. An unaligned window reverses the bits inside
every octet (`brev`), which turns the octet layout into the plain least-significant-first
layout, shifts there, and reverses back. `brev` is three mask-and-shift rounds over the whole
number, so a window costs a fixed number of big-number operations (`>>>`, `<<<`, `&&&`, `|||`,
`%`, `*`, `/`, `^`), each of which the kernel runs with GMP. The operations themselves are not
constant time: building the masks (`rep`) and each operation are linear or worse in the size of
the operands. What the layout avoids is per-bit or per-octet recursion and the materialisation
of `List Bool`.

`Silmaril.Formats.Compression.Bit` (the standalone `Bool` bit API beside DEFLATE) has the same
MSB-first octet convention in `Bit.fromUInt8`, but `Formats` is downstream of `Prelude` in
`regions.toml`, so this module does not import it. `KBits.Bit` is a separate `abbrev` for the
same type, `Bool`; the two names are interchangeable, and a later change in `Formats` may
restate its byte conversions against `Packed.octetBits`.
-/

@[expose] public section

namespace Silmaril.KBits

/-- A bit. The list view of `Silmaril.KBits` is `List Bit`, most significant bit first. -/
abbrev Bit := Bool

namespace Packed

/-- The position, in a packed value, of logical bit `i` (bit `7 - i % 8` of octet `i / 8`). -/
def pos (i : Nat) : Nat := i / 8 * 8 + (7 - i % 8)

/-- Logical bit `i` of the packed value `v`. -/
def pbit (v i : Nat) : Bool := v.testBit (pos i)

/-- The number of octets that hold `w` bits. -/
def octets (w : Nat) : Nat := (w + 7) / 8

/-- `k` copies of the octet `m`: the mask with octet pattern `m` over `k` octets. -/
def rep (k m : Nat) : Nat := m * ((2 ^ (8 * k) - 1) / 255)

/-- One mask round: inside each of `k` octets, move the bits of `hi` down by `s` and the bits
of `lo` up by `s`. -/
def swap (k s hi lo x : Nat) : Nat := ((x &&& rep k hi) >>> s) ||| ((x &&& rep k lo) <<< s)

/-- Reverse the bits inside each of the low `k` octets of `v`, dropping the rest. This maps the
octet layout to the least-significant-first layout and back. -/
def brev (k v : Nat) : Nat := swap k 1 0xAA 0x55 (swap k 2 0xCC 0x33 (swap k 4 0xF0 0x0F v))

/-- The canonical packed value of the `w` bits of `v` from logical offset `off`. -/
def window (v off w : Nat) : Nat :=
  if off % 8 = 0 ∧ w % 8 = 0 then (v >>> off) % 2 ^ w
  else brev (octets w) ((brev (octets (off + w)) v >>> off) % 2 ^ w)

/-- The canonical `wa`-bit value `a` followed by the canonical `wb`-bit value `b`. -/
def cat (wa a wb b : Nat) : Nat :=
  if wa % 8 = 0 then a ||| (b <<< wa)
  else brev (octets (wa + wb)) (brev (octets wa) a ||| (brev (octets wb) b <<< wa))

/-- The least-significant-first value of a bit list. -/
def lsbVal : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * lsbVal bs

/-- The canonical packed value of a bit list. -/
def ofList (bs : List Bool) : Nat := brev (octets bs.length) (lsbVal bs)

/-- `x` is the canonical packed value of the bits `f 0, …, f (w - 1)`: logical bit `i < w` of
`x` is `f i` and every other bit of `x` (padding and above) is zero. -/
def Repr (w : Nat) (f : Nat → Bool) (x : Nat) : Prop :=
  ∀ j, x.testBit j = (decide (pos j < w) && f (pos j))

/-- `x` is canonical for `w` bits: its padding and everything above it are zero. -/
def Canonical (w x : Nat) : Prop := Repr w (pbit x) x

/-- The `w` logical bits of the packed value `v`. -/
def toList (w v : Nat) : List Bool := (List.range w).map (pbit v)

/-- The eight bits of an octet, most significant first. -/
def octetBits (b : UInt8) : List Bool := toList 8 b.toNat

end Packed

end Silmaril.KBits
