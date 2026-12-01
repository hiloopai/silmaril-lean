module

public import Silmaril.Machine.Page.Quotient
public import Silmaril.Prelude.Page.KBytesAdapter
import Silmaril.Prelude.Bytes.Thms

/-! # Page byte materializers: encoders and decoders

Byte-materializing encoders and decoders for `Machine.Page.Page h`:

* `Page.toList p` — a `List UInt8` of length `2^h`, built tree-guided from `p`.
* `Page.ofList l hl` — a `Page h` from a `List UInt8` with an exact-length proof (no silent
  padding; the caller supplies `hl : l.length = 2^h`).
* `Page.toByteArray p` — a `ByteArray` of size `2^h`.
* `Page.ofByteArray a ha` — a `Page h` from a `ByteArray` with an exact-size proof.
* `Page.toKBytesPage p` — encode `p` as a `KBytesPage (2^h)`.  For `uniform 0`: O(1)
  `KBytes.zeros` constructor.  For nonzero `uniform b` at height `h ≥ 1`: O(h) tree nodes via
  the `half ++ half` decomposition.
* `KBytesPage.toPage k` — decode a `KBytesPage (2^h)` to a `Page h` via `PageVal.toPage`;
  reads each byte via `KBytes.byte` and builds a compressed tree.

## `KBytesPage (2^h)` — shared from `Silmaril.Prelude.Page.KBytesAdapter`

This module uses the shared `Silmaril.KBytesPage n` from `#6714`, which bundles:
```
structure KBytesPage (n : Nat) where
  bytes     : KBytes
  bytes_wf  : bytes.wf = true
  bytes_len : bytes.len = n
```

## `Page.ofFun` — thin alias for `PageVal.toPage` from `#6742`

`Page.ofFun f = PageVal.toPage f` where `PageVal (2^h) = Fin (2^h) → UInt8`.
This reuses the constructive encoder from the Quotient module rather than duplicating it.

## Design notes

**No silent padding.** `ofList` and `ofByteArray` require exact-width proofs from the caller.

**KBytes encoding cost.**
- `uniform 0` at any height → `KBytesPage.zeros (2^h)` (a single leaf, O(1)).
- `uniform b` (b ≠ 0) at height 0 → single `KBytes.leaf 1 b.toNat` (O(1)).
- `uniform b` (b ≠ 0) at height h+1 → `half ++ half` where `half` encodes `uniform b` at h.
  Total: O(h) `KBytes` nodes, O(h) constructor calls.
- `branch l r` → structural recursion.

**Denotational correctness** (not structural identity).  The encoder/decoder commutation theorems
in `Thms.lean` express correctness via `Page.readFin`, which is the bridge to `PageData.PageVal`.

**BytesLike adapter.** `Page.bytesLike h` is re-exported from `Silmaril.Machine.Page.PageLike`
(#6734) in `Thms.lean`.  It is **not** a global instance.

## Relationship to upstream PRs

* Uses `KBytesPage (2^h)` from `Silmaril.Prelude.Page.KBytesAdapter` (#6714).
* Uses `PageVal.toPage` from `Silmaril.Machine.Page.Quotient` (#6742).
* Re-exports `Page.bytesLike` from `Silmaril.Machine.Page.PageLike` (#6734) in `Thms.lean`.
* Does not duplicate `PageLike`/Quotient (#6714) or the bridge (#6734/#6742).
* Every commutation theorem uses `Page.readFin` directly.
-/

@[expose] public section

namespace Silmaril.Machine.Page

open Silmaril

-- Suppress dupNamespace: `Page.X` inside `namespace Silmaril.Machine.Page`
-- is a deliberate naming convention shared with the parent Page modules.
set_option linter.dupNamespace false

/-! ## Shared page-size alias -/

/-- The number of bytes in a height-`h` page: `2^h`. -/
abbrev pageBytes (h : Nat) : Nat := 2 ^ h

/-! ## List encoder -/

/-- Encode a `Page h` as a `List UInt8` of exactly `2^h` bytes.
Built tree-guided: `uniform b` expands to `List.replicate (2^h) b`;
`branch l r` appends the two halves. -/
def Page.toList : {h : Nat} → Page h → List UInt8
  | h, .uniform b   => List.replicate (2 ^ h) b
  | _h + 1, .branch l r => l.toList ++ r.toList

/-! ## Arithmetic helpers for sub-index bounds (internal) -/

theorem _pageBytes_succ (h : Nat) : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by
  rw [Nat.pow_succ]; omega

/-! ## `Page.ofFun` — thin alias for `PageVal.toPage` -/

/-- Build a `Page h` from a function `Fin (2^h) → UInt8`.
This is a thin alias for `PageVal.toPage`.  The `mkBranch` smart constructor
normalises equal-uniform halves. -/
abbrev Page.ofFun {h : Nat} (f : Fin (2 ^ h) → UInt8) : Page h :=
  PageVal.toPage f

/-! ## List decoder -/

/-- Build a `Page h` from a `List UInt8` whose length is exactly `2^h`.
The caller-supplied proof `hl : l.length = 2^h` rules out silent padding. -/
def Page.ofList {h : Nat} (l : List UInt8) (hl : l.length = 2 ^ h) : Page h :=
  Page.ofFun (fun i => l.get ⟨i.val, by rw [hl]; exact i.isLt⟩)

/-! ## ByteArray encoder/decoder -/

/-- Encode a `Page h` as a `ByteArray` of size `2^h`. -/
def Page.toByteArray {h : Nat} (p : Page h) : ByteArray := ⟨⟨p.toList⟩⟩

/-- Build a `Page h` from a `ByteArray` of exact size `2^h`.
The proof `ha : a.size = 2^h` is required; no silent padding. -/
def Page.ofByteArray {h : Nat} (a : ByteArray) (ha : a.size = 2 ^ h) : Page h :=
  Page.ofFun (fun i => a[i.val]'(by rw [ha]; exact i.isLt))

/-! ## KBytes encoder (tree-guided, uniform helper) -/

-- Named helper: avoids anonymous proof terms that break cross-module simp.
theorem _uniformToKBytesNz_succ_len (h : Nat) (hv : KBytes) (hlen : hv.len = 2 ^ h) :
    hv.len + hv.len = 2 ^ (h + 1) := by
  rw [hlen]; have := _pageBytes_succ h; omega

/-- Internal: encode a *nonzero* uniform byte at any height, tree-guided. -/
def _uniformToKBytesNz : (h : Nat) → (b : UInt8) → KBytesPage (2 ^ h)
  | 0, b =>
    ⟨KBytes.leaf 1 b.toNat, rfl, rfl⟩
  | h + 1, b =>
    let half := _uniformToKBytesNz h b
    { bytes    := half.bytes ++ half.bytes
      bytes_wf := KBytes.wf_append half.bytes_wf half.bytes_wf
      bytes_len := _uniformToKBytesNz_succ_len h half.bytes half.bytes_len }

/-- Encode a uniform page of byte `b` at height `h` as a `KBytesPage (2^h)`.

**Cost**:
- `b = 0`: `KBytesPage.zeros (2^h)` (a single leaf, O(1) constructor work).
- `b ≠ 0, h = 0`: single `KBytes.leaf 1 b.toNat` (O(1)).
- `b ≠ 0, h ≥ 1`: `half ++ half` where `half` is the encoding at height h-1.
  Total: O(h) `KBytes` nodes and O(h) constructor calls. -/
def uniformToKBytes (h : Nat) (b : UInt8) : KBytesPage (2 ^ h) :=
  if b = 0 then KBytesPage.zeros (2 ^ h) else _uniformToKBytesNz h b

-- Named helper for branch case; keeps toKBytesPage's equational theorems clean.
theorem _toKBytesPage_branch_len (h : Nat) (lk rk : KBytesPage (2 ^ h)) :
    lk.bytes.len + rk.bytes.len = 2 ^ (h + 1) := by
  rw [lk.bytes_len, rk.bytes_len]; have := _pageBytes_succ h; omega

/-- Encode a `Page h` as a `KBytesPage (2^h)`.

For `uniform b` pages the encoding is tree-guided via `uniformToKBytes`.
For `branch l r` pages it is structural recursion. -/
def Page.toKBytesPage : {h : Nat} → Page h → KBytesPage (2 ^ h)
  | _, .uniform b     => uniformToKBytes _ b
  | h + 1, .branch l r =>
    let lk := l.toKBytesPage
    let rk := r.toKBytesPage
    { bytes    := lk.bytes ++ rk.bytes
      bytes_wf := KBytes.wf_append lk.bytes_wf rk.bytes_wf
      bytes_len := _toKBytesPage_branch_len h lk rk }

/-! ## KBytes decoder -/

/-- Build a `Page h` from a `KBytesPage (2^h)` via `PageVal.toPage`.

Reads each byte via `KBytes.byte` (tree descent), then builds a compressed `Page h`
using `mkBranch` (which collapses equal-uniform subtrees).

**Cost**: each `KBytes.byte` call descends the tree; `PageVal.toPage` calls `mkBranch`
at each level. For well-formed sparse trees this is O(2^h · tree_height + h · 2^h).
For the common case of a uniform all-zero KBytes tree (from `zeros`), `KBytes.byte`
still scans the leaf but `mkBranch` collapses uniforms, producing a single `uniform 0`. -/
def KBytesPage.toPage {h : Nat} (k : KBytesPage (2 ^ h)) : Page h :=
  Page.ofFun (fun i => UInt8.ofNat (k.bytes.byte i.val))

end Silmaril.Machine.Page
