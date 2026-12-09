module

public import Silmaril.Crypto.Blake3.O256.Defs
public import Silmaril.Prelude.Sector.Digits.Defs
public import Silmaril.Prelude.Sector.Storage.Defs

/-! # Storage pages as perfect trees of `O256` lanes

`LaneTree h` is a perfect binary tree of height `h` whose `2 ^ h` leaves are 256-bit lanes
(`Silmaril.Crypto.Blake3.O256`, i.e. `BitVec 256`); it holds `32 * 2 ^ h` bytes. `LanePage` is
`LaneTree 7`: 128 lanes, 4096 bytes.

**Byte order (explicit).** Lanes are in stream order, left to right: lane `k` holds bytes
`[32 k, 32 k + 32)`. Within a lane the order is little-endian: byte `j` of the lane is bits
`[8 j, 8 j + 8)` of the `BitVec` (`Base256.digit w.toNat j`). This is the byte order of `O256`
in `Silmaril.Crypto.Blake3.O256` (word `i` of a CV at bits `[32 i, 32 i + 32)`, little-endian
bytes as in `digestBytes`), so a chaining value stored in a lane reads back as its digest bytes.

**Chunks.** A 1024-byte BLAKE3 chunk is a subtree of height 5 (32 lanes); `chunk p q` takes it
by two `left`/`right` steps and packs it into one number with `LaneTree.toNat` (no byte list).

The theorems are in `Silmaril.Machine.PageStorage.Lanes.Thms`.
-/

@[expose] public section

namespace Silmaril.Machine.PageStorage

open Silmaril.Crypto.Blake3

/-- A perfect binary tree of height `h` with `O256` lanes at the leaves. -/
inductive LaneTree : Nat → Type where
  | leaf (lane : O256) : LaneTree 0
  | node {h : Nat} (left right : LaneTree h) : LaneTree (h + 1)

/-- A 4096-byte storage page as 128 `O256` lanes. -/
abbrev LanePage := LaneTree 7

namespace LaneTree

/-- The lanes, left to right. -/
def lanes : {h : Nat} → LaneTree h → List O256
  | _, .leaf w => [w]
  | _, .node l r => l.lanes ++ r.lanes

/-- The bytes in stream order: each lane's 32 little-endian bytes, lane by lane. -/
def toListLE : {h : Nat} → LaneTree h → List UInt8
  | _, .leaf w => KBytes.unpack 32 w.toNat
  | _, .node l r => l.toListLE ++ r.toListLE

/-- The little-endian value of the bytes (`< 2 ^ (256 * 2 ^ h)`). -/
def toNat : {h : Nat} → LaneTree h → Nat
  | _, .leaf w => w.toNat
  | h + 1, .node l r => l.toNat + 2 ^ (256 * 2 ^ h) * r.toNat

/-- Byte `i` (meaningful for `i < 32 * 2 ^ h`). -/
def get : {h : Nat} → LaneTree h → Nat → UInt8
  | _, .leaf w, i => Base256.digit w.toNat i
  | h + 1, .node l r, i => if i < 32 * 2 ^ h then l.get i else r.get (i - 32 * 2 ^ h)

/-- Replace byte `i` (no effect for `i ≥ 32 * 2 ^ h`). Copies the path to one lane. -/
def set : {h : Nat} → LaneTree h → Nat → UInt8 → LaneTree h
  | _, .leaf w, i, b => if i < 32 then .leaf (BitVec.ofNat 256 (Base256.setDigit w.toNat i b))
      else .leaf w
  | h + 1, .node l r, i, b =>
    if i < 32 * 2 ^ h then .node (l.set i b) r else .node l (r.set (i - 32 * 2 ^ h) b)

/-- The tree with bytes `bs`, for `bs.length = 32 * 2 ^ h`: split at the halfway byte, and pack
each 32-byte piece into a lane. -/
def ofListLE : (h : Nat) → List UInt8 → LaneTree h
  | 0, bs => .leaf (BitVec.ofNat 256 (KBytes.leVal bs))
  | h + 1, bs =>
    .node (ofListLE h (bs.take (32 * 2 ^ h))) (ofListLE h (bs.drop (32 * 2 ^ h)))

/-- Every lane `w`. -/
def replicate : (h : Nat) → O256 → LaneTree h
  | 0, w => .leaf w
  | h + 1, w => .node (replicate h w) (replicate h w)

def left : {h : Nat} → LaneTree (h + 1) → LaneTree h
  | _, .node l _ => l

def right : {h : Nat} → LaneTree (h + 1) → LaneTree h
  | _, .node _ r => r

end LaneTree

namespace LanePage

/-- The height-5 subtree (32 lanes, 1024 bytes) holding chunk `q`. -/
def quarter (p : LanePage) (q : Fin 4) : LaneTree 5 :=
  let half : LaneTree 6 := if q.val < 2 then p.left else p.right
  if q.val % 2 = 0 then half.left else half.right

/-- Chunk `q`, packed from its 32 lanes as one number. -/
def chunk (p : LanePage) (q : Fin 4) : Blake3Chunk := Blake3Page.ofNatWrap (quarter p q).toNat

instance : StoragePage LanePage where
  zero := LaneTree.replicate 7 0
  ofListLE := LaneTree.ofListLE 7
  toListLE := LaneTree.toListLE
  getByte p i := p.get i.val
  setByte p i b := p.set i.val b
  chunk := chunk

end LanePage

end Silmaril.Machine.PageStorage
