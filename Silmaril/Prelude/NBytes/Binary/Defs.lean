module

public import Silmaril.Prelude.NBytes.Defs
public import Silmaril.Prelude.Bytes.Defs

/-! # N-ary ↔ binary byte-sequence conversions (`Silmaril.NBytes.Binary`)

Conversions between `NBytes` (n-ary byte-payload tree) and `KBytes`
(binary byte rope). Both types share the same logical byte stream up to
the `UInt8.ofNat` injection.

## Conversions

* `toKBytes t` — **specification bridge** (not efficient): folds over `t.toList`
  (the in-order byte stream as `List Nat`), building a left-chain of single-byte
  leaves: `KBytes.leaf 1 b` for each `b`.  Packed leaves of `NBytes` are
  decomposed byte by byte.  For well-formed `t`,
  `(toKBytes t).len = t.byteLen` and `(toKBytes t).toList = t.toList.map UInt8.ofNat`.
  Do not use `(toKBytes t).len` as a throughput benchmark for packed NBytes; for
  structure-preserving projection a future revision may map each `NTree.leaf (NBytes.rawPayload n v)`
  directly to `KBytes.leaf n v`.
* `ofKBytes kb` — mirror a binary byte rope into an n-ary tree by structural
  recursion on `KBytes`.  `KBytes.leaf n v` → `NTree.leaf (NBytes.rawPayload n v)`;
  `KBytes.node _ l r` → a binary branch.  Always well-formed;
  `(ofKBytes kb).toList.map UInt8.ofNat = kb.toList` and
  `(ofKBytes kb).byteLen = kb.toList.length` (unconditional), and
  `(ofKBytes kb).byteLen = kb.len` only when `kb.wf = true`.

## Malformed-cache behaviour

For a structurally malformed KBytes node such as `KBytes.node 999 (.leaf 1 0) (.leaf 1 0)`:
- `kb.len = 999` (the raw cached value)
- `(ofKBytes kb).byteLen = 2` (correctly recomputed from the children)
- `kb.toList.length = 2` (structural byte count)
The unconditional theorems use `kb.toList.length`; the conditional `byteLen_ofKBytes_wf`
requires `kb.wf = true` to relate the two.

## Packed/individual-byte identity

A single-byte `NBytes` leaf `NTree.leaf (NBytes.rawPayload 1 b)` has `toList = [b % 256]`.
`flatByteBranch bs` builds a flat NBytes from a byte list; its `toList =
bs.map (· % 256)`.  For bytes already in `[0, 255]` the `% 256` is a no-op.

## Projection seam

`toKBytes` and `ofKBytes` define the boundary between n-ary and binary byte
storage for later dual-indexed integration, without importing unmerged code.
-/

@[expose] public section
namespace Silmaril.NBytes

/-! ## N-ary → binary -/

/-- Convert an n-ary byte tree to a binary rope of single-byte leaves.
    **Specification bridge**: folds over `t.toList` (the in-order byte stream as `List Nat`);
    each byte `b` becomes `KBytes.leaf 1 b`.  Packed multi-byte `NBytes` leaves are
    decomposed byte by byte.  The byte stream is preserved:
    `(toKBytes t).toList = t.toList.map UInt8.ofNat`.  For well-formed `t`,
    `(toKBytes t).len = t.byteLen`.  This bridge is intended for denotational proofs;
    for efficiency-sensitive paths use a structure-preserving projection instead. -/
def toKBytes (t : NBytes) : KBytes :=
  t.toList.foldl (fun acc b => acc ++ KBytes.leaf 1 b) KBytes.empty

/-! ## Binary → n-ary -/

/-- Mirror a binary byte rope into an n-ary tree.  Leaves map to leaves
    with the same `(len, val)` payload; `KBytes.node` becomes a binary
    n-ary branch with two children.  Always well-formed;
    `(ofKBytes kb).byteLen = kb.len`. -/
def ofKBytes : KBytes → NBytes
  | .leaf n v => NTree.leaf (NBytes.rawPayload n v)
  | .node _ l r =>
    let l' := ofKBytes l
    let r' := ofKBytes r
    NTree.branch [l', r'] [l'.byteLen, r'.byteLen] (l'.byteLen + r'.byteLen)

/-! ## Packed/individual-byte identity -/

/-- A flat NBytes branch of individual byte values.
    Each entry `b ∈ bs` becomes a singleton leaf `NTree.leaf (NBytes.rawPayload 1 b)`;
    `toList` recovers `bs.map (· % 256)`.  When all `b < 256` this is
    just `bs`. -/
def flatByteBranch (bs : List Nat) : NBytes :=
  NTree.branch (bs.map (fun b => NTree.leaf (NBytes.rawPayload 1 b)))
    (List.replicate bs.length 1)
    bs.length

/-- The single-byte identity: `NBytes.toList (NTree.leaf (NBytes.rawPayload 1 b)) = [b % 256]`.
    Note: dot notation `(NTree.leaf (NBytes.rawPayload 1 b) : NBytes).toList` resolves to `NTree.toList`
    rather than `NBytes.toList` (since `NBytes` is an `abbrev`), so we use explicit
    `NBytes.toList` here. -/
theorem singleByte_toList (b : Nat) :
    NBytes.toList (NTree.leaf (NBytes.rawPayload 1 b)) = [b % 256] := by
  simp [NBytes.toList, NTree.toList, NBytes.leafBytes, NBytes.rawPayload,
    PackedBytes.toList, PackedNat.toListLE, PackedNat.val_ofNatWrap, KBytes.unpack]

end Silmaril.NBytes
