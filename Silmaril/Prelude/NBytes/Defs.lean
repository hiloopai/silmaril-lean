module

public import Silmaril.Prelude.NTree.Defs
public import Silmaril.Prelude.PackedBytes.Thms
import Init.Omega

/-! # N-ary byte-sequence storage (`Silmaril.NBytes`)

`NBytes` is an n-ary tree where each leaf holds a dependent **byte payload**
`⟨len, bytes : PackedBytes len⟩`.
The leaf contributes `len` bytes to the total byte count.  Every branch caches per-child
**byte lengths** (not payload counts), so routing into the tree is by byte offset.

## Design
`NBytes := NTree NBytes.Payload`, specialised with `leafSize payload := payload.length`.  The measure
is the total byte count; the cache is correct iff the cached `childSize` lists and `totalSize` agree
with the actual byte lengths.

## Key operations
* `NBytes.singleton len val` – a single raw-compatible byte payload.
* `NBytes.byteLen` – the cached total byte count.
* `NBytes.wf` – Bool check that all caches agree with the actual byte count.
* `NBytes.toList` – the in-order byte stream as `List Nat`.  Specification: every other operation
  is correct iff consistent with `toList`.
* `NBytes.get?` – lookup the byte at logical byte-offset `b`; routes by cached lengths, no flat.

## toList and get? are byte-stream operations
`NBytes.toList t : List Nat` has one entry per byte.  A raw leaf of length `3` and value
`0xABCDEF` contributes
three bytes `[0xEF, 0xCD, 0xAB]` (little-endian: byte 0 = 0xEF, byte 1 = 0xCD, byte 2 = 0xAB).
`NBytes.get? t b` returns the byte at offset `b`, matching `(NBytes.toList t)[b]?` for
well-formed trees.

## Leaves are single payloads
Each leaf holds one dependent `⟨len, PackedBytes len⟩` payload.  `rawPayload` preserves the old
wrapping behavior for values with high bits.  Setting `len = 0` creates a zero-byte leaf.
-/

@[expose] public section
namespace Silmaril

namespace NBytes

/-- A named dynamic NBytes leaf payload. -/
structure Payload where
  length : Nat
  bytes : PackedBytes length

namespace Payload

@[inline] def val (p : Payload) : PackedBytes p.length := p.bytes

@[inline] def toList (p : Payload) : List UInt8 := p.bytes.toList

@[inline] def toByteArray (p : Payload) : ByteArray := p.bytes.toByteArray

end Payload

end NBytes

/-- An n-ary tree of dependent packed byte payloads. -/
abbrev NBytes := NTree NBytes.Payload

namespace NBytes

/-! ## Measure: `leafSize ⟨len, _⟩ = len` -/

/-- The byte-length leaf-size function. -/
@[inline] def byteLeafSize : Payload → Nat := Payload.length

/-- The actual total byte length of `t` (without using the cache). -/
@[inline] def byteMeasure : NBytes → Nat := NTree.measure byteLeafSize

/-- The cached total byte length. -/
def byteLen : NBytes → Nat
  | NTree.leaf payload => payload.length
  | NTree.branch _ _ tot => tot

/-! ## Well-formedness -/

/-- `wf t = true` iff all branch caches equal the actual byte lengths. -/
@[inline] def wf : NBytes → Bool := NTree.wf byteLeafSize

/-! ## Denotation: in-order byte stream -/

/-- Expand a dependent packed payload into its little-endian bytes. -/
def leafBytes : NBytes.Payload → List Nat :=
  fun payload => payload.bytes.toList.map UInt8.toNat

/-- `leafBytes` has the expected length. -/
theorem leafBytes_length (payload : NBytes.Payload) :
    (leafBytes payload).length = payload.length := by
  simp [leafBytes, payload.bytes.length_toList]

/-- The in-order byte stream.  `toList t` has one entry per byte.
    Specification: every other byte-access operation is consistent with `toList`. -/
@[inline] def toList : NBytes → List Nat := NTree.toList leafBytes

/-! ## Indexed byte lookup -/

/-- Look up the byte at byte-offset `b` within leaf payload `p`.
    Returns byte `b` as `val / 256^b % 256` when `b < len`, else `none`. -/
@[inline] def leafGet (b : Nat) (payload : NBytes.Payload) : Option Nat :=
  if b < payload.length then some (payload.bytes.toPacked.getByte b |>.toNat) else none

/-- Look up the byte at byte-offset `b`.  For well-formed trees, equals `toList t [b]`.
    Uses cached byte lengths for routing; no flattening. -/
@[inline] def get? : NBytes → Nat → Option Nat := NTree.get? leafGet

/-! ## Constructors -/

/-- The empty byte tree (zero bytes). -/
@[inline] def empty : NBytes := NTree.empty

/-- A raw-compatible payload. Values above the fixed width are wrapped explicitly. -/
def rawPayload (len val : Nat) : Payload :=
  ⟨len, ⟨PackedNat.ofNatWrap val⟩⟩

/-- A checked payload. Values with any high bit are rejected. -/
def checkedPayload? (len val : Nat) : Option Payload :=
  (PackedBytes.ofNat? val).map (fun bytes => ⟨len, bytes⟩)

/-- A tree containing one raw-compatible payload. -/
@[inline] def singleton (len val : Nat) : NBytes := NTree.leaf (rawPayload len val)

/-- A tree containing one checked payload, when the raw value fits. -/
def singletonChecked? (len val : Nat) : Option NBytes :=
  (checkedPayload? len val).map NTree.leaf

/-- Build a well-formed n-ary branch from a Fin-indexed family of byte trees.
    This is the genuine `(arity : Nat) (children : Fin arity → NBytes)` constructor. -/
def ofFin (n : Nat) (children : Fin n → NBytes) : NBytes :=
  let csz := List.ofFn (fun i => (children i).byteLen)
  let tot := csz.sum
  NTree.branch (List.ofFn children) csz tot

end NBytes

end Silmaril
