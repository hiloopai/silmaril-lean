module

public import Silmaril.Prelude.Bits.Packed.Defs
public import Silmaril.Prelude.Bytes.Defs

/-! # Kernel bits (`Silmaril.KBits`)

A bit string the Lean kernel can read quickly. It has the shape of `Silmaril.KBytes`: a binary
tree whose leaves are packed natural numbers and whose nodes cache their length (`wf`). A leaf
`leaf n v` holds `n` bits of `v` in the octet layout of `Silmaril.KBits.Packed`: logical bit `i`
is bit `7 - i % 8` of octet `i / 8`, octets little-endian. That is the layout of a `KBytes`
leaf, so

* `ofKBytes` turns kernel bytes into kernel bits by relabelling lengths (`8 * n` bits for `n`
  bytes); it copies no leaf and does no big-number work;
* `toKBytes?` is the checked aligned way back: `none` unless the length is a multiple of 8, and
  it reuses every byte-aligned leaf unchanged (`toKBytes?_ofKBytes`).

The specification is `toList : KBits → List Bit`, most significant bit of each octet first,
with exactly `len` bits. Bit offsets are arbitrary:

* `read t off w` is the canonical packed value (`Packed.Repr`) of the `w` bits at `off`,
  including unaligned windows and windows that straddle leaves;
* `slice t off w` is those bits as a tree, sharing the untouched subtrees;
* `window t off w` is those bits as kernel bytes with explicit padding: `octets w` bytes whose
  final `8 * octets w - w` low bits are zero, together with the logical length `w` (`Padded`).

**Cost.** `read` and `slice` do one comparison per node on the path, a fixed number of
big-number operations per leaf they touch, and (for `read`) per node the window straddles. A
straddle whose left part is a whole number of octets joins with `|||` and `<<<`; otherwise it
pays three `brev` passes (each builds its masks) over at most the joined size. Big-number
operations are linear or worse in their operand size, so none of this is constant time; what it
avoids is per-bit recursion and any `List Bool`. `benchmarks/kernel-bits` records measured kernel budgets.

Leaves are not required to be canonical: bits of `v` beyond the leaf length are ignored, as the
high digits of a `KBytes` leaf are.
-/

@[expose] public section

namespace Silmaril

/-- Bits as a length-cached binary tree of packed leaves (octet layout). -/
inductive KBits where
  /-- `len` bits; bit `i` is `Packed.pbit val i` (bit `7 - i % 8` of octet `i / 8`). -/
  | leaf (len val : Nat)
  /-- The bits of `left` then `right`; `len` caches their total length (`wf`). -/
  | node (len : Nat) (left right : KBits)
  deriving Inhabited

namespace KBits

/-- The cached length, in bits. -/
def len : KBits → Nat
  | leaf n _ => n
  | node n _ _ => n

/-- The bits, in order. This is the specification of every operation. -/
def toList : KBits → List Bit
  | leaf n v => Packed.toList n v
  | node _ l r => l.toList ++ r.toList

/-- Cached lengths are correct. -/
def wf : KBits → Bool
  | leaf _ _ => true
  | node n l r => n == l.len + r.len && l.wf && r.wf

/-- The empty bit string. -/
def empty : KBits := leaf 0 0

/-- One canonical leaf holding a bit list. -/
def ofList (bs : List Bit) : KBits := leaf bs.length (Packed.ofList bs)

/-- Concatenation: one node. -/
def append (a b : KBits) : KBits := node (a.len + b.len) a b

instance : Append KBits := ⟨append⟩

/-- The canonical packed value of the `w` bits at `off` (meaningful when `off + w ≤ len`). A
window inside one leaf is one `Packed.window`; a window across a node joins the two sides with
`Packed.cat`. -/
def read : KBits → Nat → Nat → Nat
  | leaf _ v, off, w => Packed.window v off w
  | node _ l r, off, w =>
    if off + w ≤ l.len then read l off w
    else if l.len ≤ off then read r (off - l.len) w
    else Packed.cat (l.len - off) (read l off (l.len - off))
      (w - (l.len - off)) (read r 0 (w - (l.len - off)))

/-- The `w` bits at `off` (meaningful when `off + w ≤ len`), sharing untouched subtrees. -/
def slice : KBits → Nat → Nat → KBits
  | leaf _ v, off, w => leaf w (Packed.window v off w)
  | node _ l r, off, w =>
    if off + w ≤ l.len then slice l off w
    else if l.len ≤ off then slice r (off - l.len) w
    else node w (slice l off (l.len - off)) (slice r 0 (w - (l.len - off)))

/-! ## Kernel bytes -/

/-- Kernel bytes as kernel bits: the same tree and leaves, lengths in bits. -/
def ofKBytes : KBytes → KBits
  | .leaf n v => leaf (8 * n) v
  | .node n l r => node (8 * n) (ofKBytes l) (ofKBytes r)

/-- Kernel bytes carrying a logical bit length: the bits are the first `bitLen` bits of
`bytes`, and the rest of `bytes` is padding. -/
structure Padded where
  /-- The logical length, in bits. -/
  bitLen : Nat
  /-- The bits, then padding. -/
  bytes : KBytes
  deriving Inhabited

/-- The bits of padded bytes, as a tree that shares the byte leaves. -/
def Padded.toKBits (p : Padded) : KBits := (ofKBytes p.bytes).slice 0 p.bitLen

/-- Padded bytes are well formed: `octets bitLen` bytes, with the padding bits zero. -/
def Padded.valid (p : Padded) : Bool :=
  let x := p.bytes.read 0 (Packed.octets p.bitLen)
  p.bytes.wf && p.bytes.len == Packed.octets p.bitLen && Packed.window x 0 p.bitLen == x

/-- The `w` bits at `off` as one padded byte leaf (meaningful when `off + w ≤ len`). -/
def window (t : KBits) (off w : Nat) : Padded :=
  ⟨w, .leaf (Packed.octets w) (t.read off w)⟩

/-- All the bits as one padded byte leaf. -/
def toPadded (t : KBits) : Padded := t.window 0 t.len

/-- The bytes of a tree all of whose nodes split at byte boundaries: leaves are relabelled,
not copied. A node whose left side is not a whole number of bytes is packed into one leaf. -/
def toKBytesAligned : KBits → KBytes
  | leaf n v => .leaf (n / 8) v
  | node n l r =>
    if l.len % 8 = 0 then .node (n / 8) (toKBytesAligned l) (toKBytesAligned r)
    else .leaf (n / 8) ((node n l r).read 0 n)

/-- The bytes, if the length is a whole number of bytes. -/
def toKBytes? (t : KBits) : Option KBytes :=
  if t.len % 8 = 0 then some t.toKBytesAligned else none

end KBits

end Silmaril
