module

public import Silmaril.Prelude.NTree.Defs
import Init.Omega

/-! # N-ary byte-sequence storage (`Silmaril.NBytes`)

`NBytes` is an n-ary tree where each leaf holds a **byte payload**: a pair `(len : Nat, val : Nat)`.
The leaf contributes `len` bytes to the total byte count.  Every branch caches per-child
**byte lengths** (not payload counts), so routing into the tree is by byte offset.

## Design
`NBytes := NTree (Nat × Nat)`, specialised with `leafSize (len, _) := len`.  The measure is the
total byte count; the cache is correct iff the cached `childSize` lists and `totalSize` agree with
the actual byte lengths.

## Key operations
* `NBytes.leaf (len, val)` – a single byte payload.
* `NBytes.byteLen` – the cached total byte count.
* `NBytes.wf` – Bool check that all caches agree with the actual byte count.
* `NBytes.toList` – the in-order byte stream as `List Nat`.  Specification: every other operation
  is correct iff consistent with `toList`.
* `NBytes.get?` – lookup the byte at logical byte-offset `b`; routes by cached lengths, no flat.

## toList and get? are byte-stream operations
`NBytes.toList t : List Nat` has one entry per byte.  A leaf `(3, 0xABCDEF)` contributes
three bytes `[0xEF, 0xCD, 0xAB]` (little-endian: byte 0 = 0xEF, byte 1 = 0xCD, byte 2 = 0xAB).
`NBytes.get? t b` returns the byte at offset `b`, matching `(NBytes.toList t)[b]?` for
well-formed trees.

## Leaves are single payloads
Each leaf holds one `(len, val)` payload.  Setting `len = 0` creates a zero-byte leaf.
-/

@[expose] public section
namespace Silmaril

/-- An n-ary tree of byte payloads.  Each leaf holds `(byteLength, value)`;
    branches cache byte lengths.  `NBytes := NTree (Nat × Nat)` with the byte-length
    measure (`leafSize (n, _) = n`). -/
abbrev NBytes := NTree (Nat × Nat)

namespace NBytes

/-! ## Measure: `leafSize (len, _) = len` -/

/-- The byte-length leaf-size function. -/
@[inline] def byteLeafSize : Nat × Nat → Nat := fun (len, _) => len

/-- The actual total byte length of `t` (without using the cache). -/
@[inline] def byteMeasure : NBytes → Nat := NTree.measure byteLeafSize

/-- The cached total byte length. -/
def byteLen : NBytes → Nat
  | NTree.leaf (len, _) => len
  | NTree.branch _ _ tot => tot

/-! ## Well-formedness -/

/-- `wf t = true` iff all branch caches equal the actual byte lengths. -/
@[inline] def wf : NBytes → Bool := NTree.wf byteLeafSize

/-! ## Denotation: in-order byte stream -/

/-- Expand a leaf payload `(len, val)` into its `len` bytes (little-endian).
    Uses `val / 256^i % 256` for byte `i`.  Zero-padded: bytes beyond the
    actual byte count in `val` are zero. -/
def leafBytes : Nat × Nat → List Nat
  | (0, _) => []
  | (n + 1, v) => v % 256 :: leafBytes (n, v / 256)

/-- `leafBytes` has the expected length. -/
theorem leafBytes_length (len val : Nat) : (leafBytes (len, val)).length = len := by
  induction len generalizing val with
  | zero => simp [leafBytes]
  | succ n ih => simp [leafBytes, ih]

/-- The in-order byte stream.  `toList t` has one entry per byte.
    Specification: every other byte-access operation is consistent with `toList`. -/
@[inline] def toList : NBytes → List Nat := NTree.toList leafBytes

/-! ## Indexed byte lookup -/

/-- Look up the byte at byte-offset `b` within leaf payload `p`.
    Returns byte `b` as `val / 256^b % 256` when `b < len`, else `none`. -/
@[inline] def leafGet (b : Nat) (p : Nat × Nat) : Option Nat :=
  let (len, val) := p
  if b < len then some (val / 256 ^ b % 256) else none

/-- Look up the byte at byte-offset `b`.  For well-formed trees, equals `toList t [b]`.
    Uses cached byte lengths for routing; no flattening. -/
@[inline] def get? : NBytes → Nat → Option Nat := NTree.get? leafGet

/-! ## Constructors -/

/-- The empty byte tree (zero bytes). -/
@[inline] def empty : NBytes := NTree.empty

/-- A tree containing one payload `(len, val)` contributing `len` bytes. -/
@[inline] def singleton (len val : Nat) : NBytes := NTree.leaf (len, val)

/-- Build a well-formed n-ary branch from a Fin-indexed family of byte trees.
    This is the genuine `(arity : Nat) (children : Fin arity → NBytes)` constructor. -/
def ofFin (n : Nat) (children : Fin n → NBytes) : NBytes :=
  let csz := List.ofFn (fun i => (children i).byteLen)
  let tot := csz.sum
  NTree.branch (List.ofFn children) csz tot

end NBytes

end Silmaril
