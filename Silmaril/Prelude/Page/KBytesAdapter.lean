module

public import Silmaril.Prelude.Page.Defs
public import Silmaril.Prelude.Bytes.Write.Thms

/-! # Exact-sized `KBytes` adapter for `PageLike`

A well-formed `KBytes` tree of exactly `n` bytes is a `PageLike` page.
The bundled type `KBytesPage n` carries the bytes and two invariants:

```
structure KBytesPage (n : Nat) where
  bytes     : KBytes
  bytes_wf  : bytes.wf = true   -- cached lengths are correct
  bytes_len : bytes.len = n     -- total length is exactly n
```

Primitive operations:

- `get p i = UInt8.ofNat (p.bytes.byte i.val)` — descends the tree.
- `set p i b` replaces byte `i` by `b` via `p.bytes.write i.val 1 b.toNat`
  — path-copying write, sharing unchanged subtrees.

Laws `GetSetSame` and `GetSetOther` are proved using `KBytes.get?_write`:
a single-byte write at `i` produces byte `b` at `i` and is transparent
at every other position.

**Cost note**: `get` and `set` both take **O(height)** kernel node operations
to descend the tree, plus **O(c / word_size)** big-number arithmetic on the
target leaf, where `c` is the leaf's byte count (`KBytes.leafBound c`).
Path-copying allocates O(height) new nodes; unchanged subtrees are shared.

`KBytes.wf` only checks that cached lengths are correct — it does **not**
guarantee balance. The height is bounded only by the tree's shape:

- `KBytesPage.zeros n` is a **single leaf** (`KBytes.zeros n = leaf n 0`,
  height 0). Both `get` and `set` perform O(n / word_size) leaf arithmetic
  with no node descent at all.
- A canonical left-balanced tree from `KBytes.ofChunks` with `k` leaves of
  at most `c` bytes has height ⌊log₂ k⌋ ≈ log₂(n / c).
- An arbitrary wf tree may have height anywhere up to O(n) if the tree is
  degenerate (e.g. built by repeated `ropeWrite`).

For comparison, the `Fin n → UInt8` instance offers O(1) `get` and O(n)
`set` (array copy), and `SizedList n` offers O(i) `get` and O(n) `set`.
-/

@[expose] public section

namespace Silmaril

/-- A well-formed `KBytes` tree of exactly `n` bytes.

Invariants:
- `bytes_wf`: the cached lengths in the tree are correct (`KBytes.wf`);
- `bytes_len`: the total cached length is `n`. -/
structure KBytesPage (n : Nat) where
  bytes     : KBytes
  bytes_wf  : bytes.wf = true
  bytes_len : bytes.len = n

namespace KBytesPage

variable {n : Nat}

/-- The all-zeros page of `n` bytes (a single leaf). -/
def zeros (n : Nat) : KBytesPage n :=
  ⟨KBytes.zeros n, KBytes.wf_zeros n, rfl⟩

/-- The index `i` is in bounds for the byte tree. -/
theorem index_lt (p : KBytesPage n) (i : Fin n) : i.val < p.bytes.len :=
  Nat.lt_of_lt_of_eq i.isLt p.bytes_len.symm

end KBytesPage

namespace PageLike

variable {n : Nat}

/-- Exact-sized `KBytes` page.

`get p i` reads byte `i` from the tree.
`set p i b` path-copies the write of byte `b` at position `i`. -/
instance instKBytesPage : PageLike (KBytesPage n) n where
  get p i := UInt8.ofNat (p.bytes.byte i.val)
  set p i b :=
    have h : i.val + 1 ≤ p.bytes.len := Nat.succ_le_of_lt (p.index_lt i)
    { bytes    := p.bytes.write i.val 1 b.toNat
      bytes_wf := KBytes.wf_write p.bytes i.val 1 b.toNat p.bytes_wf h
      bytes_len := by rw [KBytes.len_write, p.bytes_len] }

/-- A single-byte write at `i` produces `b` at `i`. -/
private theorem get?_same (p : KBytesPage n) (i : Fin n) (b : UInt8) :
    (p.bytes.write i.val 1 b.toNat).get? i.val = some b := by
  rw [KBytes.get?_write p.bytes p.bytes_wf b.toNat (Nat.succ_le_of_lt (p.index_lt i))]
  simp [UInt8.ofNat_toNat]

/-- A single-byte write at `i` leaves position `j ≠ i` unchanged. -/
private theorem get?_other (p : KBytesPage n) (i j : Fin n) (b : UInt8) (h : i ≠ j) :
    (p.bytes.write i.val 1 b.toNat).get? j.val = p.bytes.get? j.val := by
  rw [KBytes.get?_write p.bytes p.bytes_wf b.toNat (Nat.succ_le_of_lt (p.index_lt i))]
  exact ite_eq_right (fun ⟨hle, hlt⟩ =>
    absurd (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hle).symm) h)

instance : GetSetSame (KBytesPage n) n where
  get_set_same p i b := by
    show UInt8.ofNat ((p.bytes.write i.val 1 b.toNat).byte i.val) = b
    have h_lt : i.val < (p.bytes.write i.val 1 b.toNat).len := by
      rw [KBytes.len_write, p.bytes_len]; exact i.isLt
    have h : (p.bytes.write i.val 1 b.toNat).get? i.val = some b := get?_same p i b
    simp only [KBytes.get?, h_lt, ite_true] at h
    exact Option.some.inj h

instance : GetSetOther (KBytesPage n) n where
  get_set_other p i j b h := by
    show UInt8.ofNat ((p.bytes.write i.val 1 b.toNat).byte j.val) =
         UInt8.ofNat (p.bytes.byte j.val)
    have h_lt : j.val < (p.bytes.write i.val 1 b.toNat).len := by
      rw [KBytes.len_write, p.bytes_len]; exact j.isLt
    have h' : (p.bytes.write i.val 1 b.toNat).get? j.val = p.bytes.get? j.val :=
      get?_other p i j b h
    simp only [KBytes.get?, h_lt, p.index_lt j, ite_true] at h'
    exact Option.some.inj h'

end PageLike

end Silmaril
