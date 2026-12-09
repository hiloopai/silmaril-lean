module

public import Silmaril.Prelude.NTokens.Thms
public import Silmaril.Prelude.NBytes.Thms

/-! # N-ary scalar benchmark: routing and cache queries on NTokens and NBytes

Both `NTokens UInt8` and `NBytes` cache a **single scalar** (token count or byte length,
respectively).  This benchmark times routed `get?` lookups at **zero, mid, end and OOB**
positions for binary (arity 2), 4-ary and 8-ary representations, and measures `wf` (cache
re-check) and `tokenCount`/`byteLen` (direct cache read).

**Relationship to benchmarks/measured-text**: the measured-text benchmark holds the same bytes
in eight representations and times full text queries (counts, line lookup, edit, join).  This
benchmark focuses on tree *structure*: routing cost vs arity and depth.  It reuses the same
corpus generator and the `#kernel_time` / `#kernel_refl` harness from that benchmark.

**Extension point for dual storage**: a follow-up benchmark for `NKDTokens` (caching both
token count and byte offset per node) will add `ndual` representations here once that PR lands.

## Representations benchmarked

| name | arity | type | leaf |
|------|-------|------|------|
| `ntok2` | 2 | `NTokens UInt8` | 1 byte token |
| `ntok4` | 4 | `NTokens UInt8` | 1 byte token |
| `ntok8` | 8 | `NTokens UInt8` | 1 byte token |
| `ntokFlat` | N | `NTokens UInt8` | 1 byte token, depth 1 |
| `ntokFin2` | 2 | `NTokens UInt8` | binary via `NTokens.ofFin` |
| `nbytes1b2` | 2 | `NBytes` | single-byte leaf `(1, b)` |
| `nbytes1b4` | 4 | `NBytes` | single-byte leaf `(1, b)` |
| `nbytes1b8` | 8 | `NBytes` | single-byte leaf `(1, b)` |

## Queries

`get?` uses cached scalar counts for routing — never flattening.  `wf` re-checks all caches.

| query | NTokens | NBytes |
|-------|---------|--------|
| `get0` | `get? t 0` | `get? t 0` |
| `getMid` | `get? t (N/2)` | `get? t (N/2)` |
| `getEnd` | `get? t (N-1)` | `get? t (N-1)` |
| `getOOB` | `get? t N = none` | `get? t N = none` |
| `count` | `t.tokenCount = N` | `t.byteLen = N` |
| `wf` | `t.wf = true` | `t.wf = true` |

## Build vs prebuilt

**Prebuilt only** (this benchmark): Python generates full tree literals; the kernel routes
without constructing.  Builder functions below are provided for documentation and for
bench.py to understand the structure.

**Build mode caveat**: these builder functions rely on `chunkBy` and `List.map` which require
many kernel reductions.  For inputs above a few bytes, the kernel may fail to reduce them
within its depth limit when evaluating routing queries.  `wf` and `tokenCount`/`byteLen`
(which read directly from the cache literal) work, but `get?` over builder output is not
kernel-verified here.  A `build` mode may be added in a follow-up once builder functions are
kernel-reducible at the target sizes.
-/

@[expose] public section

namespace NaryScalar

open Silmaril Silmaril.NTree Silmaril.NTokens Silmaril.NBytes

/-! ## Local builder functions (documentation / bench.py reference)

These build balanced n-ary trees.  They are **not** tested via `decide +kernel` for inputs
larger than the small 8-byte sample, due to the kernel depth limit noted above.
-/

/-- Split `xs` into chunks of size `max 1 width` (fuel bounds total chunks). -/
def chunkBy (width fuel : Nat) (xs : List α) : List (List α) :=
  match fuel, xs with
  | 0, _ => [xs]  -- safety: return whole as one chunk on fuel exhaust
  | _, [] => []
  | n + 1, xs =>
    let w := max 1 width
    xs.take w :: chunkBy width n (xs.drop w)

/-- Build a balanced `arity`-ary `NTokens UInt8` tree from a byte list.
    For `bs.length ≤ arity`, produces a single branch with `bs.length` leaves (depth 1).
    For larger inputs, recursively splits into `arity` roughly equal parts.
    Fuel parameter prevents non-termination; `bs.length + 1` is always sufficient. -/
def ntokNAryGo (arity fuel : Nat) : List UInt8 → NTokens UInt8
  | [] => NTree.empty
  | [b] => NTree.leaf b
  | bs =>
    if fuel = 0 then NTree.empty
    else
      let k := min bs.length arity
      let partSize := (bs.length + k - 1) / k
      let parts := chunkBy partSize (bs.length / (max 1 partSize) + 2) bs
      let children := parts.map (ntokNAryGo arity (fuel - 1))
      let sizes := children.map NTokens.tokenCount
      NTree.branch children sizes sizes.sum

/-- Balanced `arity`-ary `NTokens UInt8` from a byte list. -/
def ntokNAry (arity : Nat) (bs : List UInt8) : NTokens UInt8 :=
  ntokNAryGo (max 2 arity) (bs.length + 1) bs

/-- Balanced binary `NTokens UInt8`, using `NTokens.ofFin 2` to construct branches.
    The resulting tree is list-backed (identical to `ntokNAry 2 bs`). -/
def ntokFin2 (fuel : Nat) (bs : List UInt8) : NTokens UInt8 :=
  match fuel, bs with
  | 0, bs => NTree.branch (bs.map NTree.leaf) (bs.map (fun _ => 1)) bs.length
  | _, [] => NTree.empty
  | _, [b] => NTree.leaf b
  | n + 1, bs =>
    let mid := bs.length / 2
    let l := ntokFin2 n (bs.take mid)
    let r := ntokFin2 n (bs.drop mid)
    NTokens.ofFin 2 fun | ⟨0, _⟩ => l | ⟨_, _⟩ => r

/-- Flat `NTokens UInt8`: a single branch with all leaves at depth 1.
    `get?` performs a linear scan (`findChild` traverses the whole size list). -/
def ntokFlat (bs : List UInt8) : NTokens UInt8 :=
  match bs with
  | [] => NTree.empty
  | [b] => NTree.leaf b
  | bs =>
    NTree.branch (bs.map NTree.leaf) (bs.map (fun _ => 1)) bs.length

/-- Build a balanced `arity`-ary `NBytes` tree from a byte list.
    Each leaf holds one byte as `(1, b.toNat)`.
    **Migration note (session 2b05af7c):** when `NBytes` migrates from `NTree (Nat × Nat)` to
    `NTree PackedByte` (or equivalent named struct), update this leaf constructor and the
    prebuilt literals `nb2S`/`nb4S`/`nb8S` below.  `NBytes.get?` returns `Option Nat`
    regardless, so agreement examples and bench.py routing claims need no change. -/
def nbytesNAryGo (arity fuel : Nat) : List UInt8 → NBytes
  | [] => NTree.empty
  | [b] => NTree.leaf (1, b.toNat)  -- raw (Nat × Nat) leaf; update when struct lands
  | bs =>
    if fuel = 0 then NTree.empty
    else
      let k := min bs.length arity
      let partSize := (bs.length + k - 1) / k
      let parts := chunkBy partSize (bs.length / (max 1 partSize) + 2) bs
      let children := parts.map (nbytesNAryGo arity (fuel - 1))
      let sizes := children.map NBytes.byteLen
      NTree.branch children sizes sizes.sum

/-- Balanced `arity`-ary `NBytes` with single-byte leaves. -/
def nbytesNAry (arity : Nat) (bs : List UInt8) : NBytes :=
  nbytesNAryGo (max 2 arity) (bs.length + 1) bs

/-! ## Small 8-byte sample corpus for agreement examples

Literals are written out directly to avoid kernel depth issues with builder functions.
"ABCDEFGH" = bytes [65, 66, 67, 68, 69, 70, 71, 72].

Binary structure (depth 2, arity 2 inner): left child = bytes 0–3, right = bytes 4–7.
4-ary structure (depth 1, 1 branch with 8 children): one flat branch.
8-ary structure (depth 1, 1 branch with 8 children): one flat branch.
-/

/-- Binary `NTokens UInt8` for `sample8` (prebuilt literal). -/
private def ntok2S : NTokens UInt8 := NTree.branch
  [ NTree.branch [NTree.leaf 65, NTree.leaf 66, NTree.leaf 67, NTree.leaf 68] [1,1,1,1] 4
  , NTree.branch [NTree.leaf 69, NTree.leaf 70, NTree.leaf 71, NTree.leaf 72] [1,1,1,1] 4
  ] [4, 4] 8

/-- 4-ary `NTokens UInt8` for `sample8` (prebuilt literal). -/
private def ntok4S : NTokens UInt8 := NTree.branch
  [ NTree.branch [NTree.leaf 65, NTree.leaf 66] [1,1] 2
  , NTree.branch [NTree.leaf 67, NTree.leaf 68] [1,1] 2
  , NTree.branch [NTree.leaf 69, NTree.leaf 70] [1,1] 2
  , NTree.branch [NTree.leaf 71, NTree.leaf 72] [1,1] 2
  ] [2, 2, 2, 2] 8

/-- 8-ary `NTokens UInt8` for `sample8` (prebuilt literal, depth 1). -/
private def ntok8S : NTokens UInt8 := NTree.branch
  [NTree.leaf 65, NTree.leaf 66, NTree.leaf 67, NTree.leaf 68,
   NTree.leaf 69, NTree.leaf 70, NTree.leaf 71, NTree.leaf 72]
  [1,1,1,1,1,1,1,1] 8

/-- Flat `NTokens UInt8` for `sample8` = same as 8-ary for N=8. -/
private def ntokFlatS : NTokens UInt8 := ntok8S

/-- Binary `NTokens UInt8` for `sample8` via `ofFin` (prebuilt literal).
    **Prebuilt-mode note**: in bench.py's prebuilt mode `ntok_fin2_lit` emits plain
    `NTree.branch` at every node, identical to `ntok_nary_lit(bs, 2)`.  It is **not**
    a distinct representation in prebuilt mode; it is kept as a labeled structural duplicate
    control.  `ntokFin2` has been removed from the active REPS list in bench.py accordingly. -/
private def ntokFin2S : NTokens UInt8 :=
  let left : NTokens UInt8 := NTree.branch [NTree.leaf 65, NTree.leaf 66, NTree.leaf 67, NTree.leaf 68] [1,1,1,1] 4
  let right : NTokens UInt8 := NTree.branch [NTree.leaf 69, NTree.leaf 70, NTree.leaf 71, NTree.leaf 72] [1,1,1,1] 4
  NTokens.ofFin 2 fun | ⟨0, _⟩ => left | ⟨_, _⟩ => right

-- Migration note (session 2b05af7c): nb2S / nb4S / nb8S use raw `NTree.leaf (Nat × Nat)`
-- leaf syntax.  After the NBytes leaf-struct migration, replace `(1, N)` with the new
-- constructor (e.g. `⟨1, N⟩` or `.mk 1 N`).  The agreement examples below use
-- `NBytes.get?` which returns `Option Nat` and do not need changing.

/-- Binary `NBytes` for `sample8` (prebuilt literal, single-byte leaves). -/
private def nb2S : NBytes := NTree.branch
  [ NTree.branch [NTree.leaf (1,65), NTree.leaf (1,66), NTree.leaf (1,67), NTree.leaf (1,68)] [1,1,1,1] 4
  , NTree.branch [NTree.leaf (1,69), NTree.leaf (1,70), NTree.leaf (1,71), NTree.leaf (1,72)] [1,1,1,1] 4
  ] [4, 4] 8

/-- 4-ary `NBytes` for `sample8` (prebuilt literal, single-byte leaves). -/
private def nb4S : NBytes := NTree.branch
  [ NTree.branch [NTree.leaf (1,65), NTree.leaf (1,66)] [1,1] 2
  , NTree.branch [NTree.leaf (1,67), NTree.leaf (1,68)] [1,1] 2
  , NTree.branch [NTree.leaf (1,69), NTree.leaf (1,70)] [1,1] 2
  , NTree.branch [NTree.leaf (1,71), NTree.leaf (1,72)] [1,1] 2
  ] [2, 2, 2, 2] 8

/-- 8-ary `NBytes` for `sample8` (prebuilt literal, single-byte leaves, depth 1). -/
private def nb8S : NBytes := NTree.branch
  [ NTree.leaf (1,65), NTree.leaf (1,66), NTree.leaf (1,67), NTree.leaf (1,68)
  , NTree.leaf (1,69), NTree.leaf (1,70), NTree.leaf (1,71), NTree.leaf (1,72)
  ] [1,1,1,1,1,1,1,1] 8

-- END DEFINITIONS

/-! ## Kernel-verified agreement on the 8-byte sample

All examples use **prebuilt literals** to stay within the kernel's reduction budget.
-/

/-! ### Well-formedness (caches agree with actual measure) -/

example : ntok2S.wf = true := by decide +kernel
example : ntok4S.wf = true := by decide +kernel
example : ntok8S.wf = true := by decide +kernel
example : ntokFin2S.wf = true := by decide +kernel
example : nb2S.wf   = true := by decide +kernel
example : nb4S.wf   = true := by decide +kernel
example : nb8S.wf   = true := by decide +kernel

/-! ### Token / byte counts (direct cache read) -/

example : ntok2S.tokenCount = 8 := by decide +kernel
example : ntok4S.tokenCount = 8 := by decide +kernel
example : ntok8S.tokenCount = 8 := by decide +kernel
example : ntokFin2S.tokenCount = 8 := by decide +kernel
example : nb2S.byteLen = 8 := by decide +kernel
example : nb4S.byteLen = 8 := by decide +kernel
example : nb8S.byteLen = 8 := by decide +kernel

/-! ### Routing agreement at zero, mid (4), end (7) and OOB (8) -/

example : ntok2S.get? 0 = some 65 ∧ ntok4S.get? 0 = some 65 ∧
          ntok8S.get? 0 = some 65 ∧ ntokFin2S.get? 0 = some 65 := by decide +kernel

example : ntok2S.get? 4 = some 69 ∧ ntok4S.get? 4 = some 69 ∧
          ntok8S.get? 4 = some 69 ∧ ntokFin2S.get? 4 = some 69 := by decide +kernel

example : ntok2S.get? 7 = some 72 ∧ ntok4S.get? 7 = some 72 ∧
          ntok8S.get? 7 = some 72 ∧ ntokFin2S.get? 7 = some 72 := by decide +kernel

example : ntok2S.get? 8 = none ∧ ntok4S.get? 8 = none ∧
          ntok8S.get? 8 = none ∧ ntokFin2S.get? 8 = none := by decide +kernel

example : nb2S.get? 0 = some 65 ∧ nb4S.get? 0 = some 65 ∧ nb8S.get? 0 = some 65 := by decide +kernel
example : nb2S.get? 4 = some 69 ∧ nb4S.get? 4 = some 69 ∧ nb8S.get? 4 = some 69 := by decide +kernel
example : nb2S.get? 7 = some 72 ∧ nb4S.get? 7 = some 72 ∧ nb8S.get? 7 = some 72 := by decide +kernel
example : nb2S.get? 8 = none   ∧ nb4S.get? 8 = none   ∧ nb8S.get? 8 = none   := by decide +kernel

/-! ### toList agreement (all arities produce the same in-order byte stream) -/

example : ntok2S.toList = ntok4S.toList ∧
          ntok2S.toList = ntok8S.toList ∧
          ntok2S.toList = ntokFin2S.toList := by decide +kernel

example : nb2S.toList = nb4S.toList ∧ nb2S.toList = nb8S.toList := by decide +kernel

/-! ### Width semantics: `byteOffset` and `tokenAtByte` are consistent -/

-- Width `w = 1`: each token is 1 byte.  Byte offset 7 = token 7, intra-token 0.
example : NTokens.byteOffset 1 7 = 7 ∧ NTokens.tokenAtByte 1 7 = (7, 0) := by decide +kernel
-- Width `w = 4`: token 1 starts at byte 4.  Byte 5 = token 1, byte 1 within it.
example : NTokens.byteOffset 4 1 = 4 ∧ NTokens.tokenAtByte 4 5 = (1, 1) := by decide +kernel

end NaryScalar
