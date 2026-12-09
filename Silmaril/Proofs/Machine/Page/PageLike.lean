module

public import Silmaril.Machine.Page.Thms
public import Silmaril.Prelude.Page.Defs
import Silmaril.Prelude.Page.Thms
import Mathlib.Tactic.Ring

/-! # `PageLike` instance and proofs for compressed kernel pages

## Contents

Typeclass instance `PageLike (Page h) (2^h)` backed by `readFin`/`updateFin`,
together with all three lawful policies:

- `GetSetSame (Page h) (2^h)` — read-after-write at the same position.
- `GetSetOther (Page h) (2^h)` — read-after-write at a different position.
- `SetToList (Page h) (2^h)` — `toList` after `set` updates exactly one element.

Multi-level descent API:

- `Page.subpage p i` — extract the `i`-th `Page h` subpage from `Page (h + k)`.
  Navigates `k` levels, left/right per bit of `i`.  Uniform fast path: a uniform
  page yields a uniform subpage without splitting.
- `subpage_read` — the byte at `j` in subpage `i` equals byte `i.val * 2^h + j`
  in the parent page (semantic round-trip / index-agreement theorem).
- `subpage_uniform` — `(.uniform b).subpage i = .uniform b`.
- `subpage_nodeCount_uniform` — O(1) node cost for uniform subpages.

These are the implementation details.  The public header
`Silmaril.Machine.Page.PageLike` re-exports everything.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.Page

open Silmaril Silmaril.Machine.Page

/-! ## Arithmetic helpers -/

/-- `2^(h + k) = 2^k * 2^h`. -/
lemma pow_hk (h k : Nat) : 2 ^ (h + k) = 2 ^ k * 2 ^ h := by ring

/-- Upper bound for a left-half byte index:
    `i < 2^k` and `j < 2^h` imply `i * 2^h + j < 2^(h + k)`. -/
lemma index_lt_of_left {k h i j : Nat}
    (hi : i < 2 ^ k) (hj : j < 2 ^ h) : i * 2 ^ h + j < 2 ^ (h + k) := by
  rw [pow_hk]
  calc i * 2 ^ h + j
      < i * 2 ^ h + 2 ^ h    := Nat.add_lt_add_left hj _
    _ = (i + 1) * 2 ^ h      := by ring
    _ ≤ 2 ^ k * 2 ^ h        := Nat.mul_le_mul_right _ hi

/-- `2^k ≤ i < 2^(k+1)` implies `i - 2^k < 2^k`. -/
lemma sub_lt_of_right {k i : Nat}
    (hge : 2 ^ k ≤ i) (hlt : i < 2 ^ (k + 1)) : i - 2 ^ k < 2 ^ k := by
  have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  omega

/-- Right-half index adjustment:
    `(i - 2^k) * 2^h + j + 2^(h+k) = i * 2^h + j` when `2^k ≤ i`. -/
lemma right_index_eq {k h i : Nat} (hge : 2 ^ k ≤ i) (j : Nat) :
    (i - 2 ^ k) * 2 ^ h + j + 2 ^ (h + k) = i * 2 ^ h + j := by
  have hpow : 2 ^ (h + k) = 2 ^ k * 2 ^ h := pow_hk h k
  have hfold : (i - 2 ^ k) * 2 ^ h + 2 ^ k * 2 ^ h = i * 2 ^ h := by
    conv_lhs => rw [← Nat.add_mul]
    rw [Nat.sub_add_cancel hge]
  omega

/-! ## `Page.subpage`: multi-level descent -/

/-- Extract the `i`-th subpage of height `h` from a `Page (h + k)`.

The page `p : Page (h + k)` has `2^k` non-overlapping subpages of height `h`,
covering `2^h` consecutive bytes each.  `subpage p i` navigates `k` levels of
the tree, following the bit-pattern of `i` at each level.

**Uniform fast path**: `(.uniform b).subpage i = .uniform b` holds because
`Page.left`/`Page.right` of a uniform page return a uniform page of the same
byte, without splitting. -/
def subpage {h : Nat} : ∀ {k : Nat}, Page (h + k) → Fin (2 ^ k) → Page h
  | 0,     p, _  => p
  | k + 1, p, i  =>
    if hlt : i.val < 2 ^ k then
      subpage p.left ⟨i.val, hlt⟩
    else
      have hge  : 2 ^ k ≤ i.val     := Nat.le_of_not_lt hlt
      have hsub : i.val - 2 ^ k < 2 ^ k := sub_lt_of_right hge i.isLt
      subpage p.right ⟨i.val - 2 ^ k, hsub⟩

/-! ## Semantic round-trip -/

/-- **Semantic round-trip** for `Page.subpage`.

The byte at position `j` in subpage `i` equals the byte at the global position
`i.val * 2^h + j` in the parent page.

```
(p.subpage i).read j = p.read (i.val * 2^h + j)
```

This is the index-agreement theorem: multi-level descent is consistent with
direct byte-level addressing.

Proof: induction on `k`, using `read_left` / `read_right` at each level. -/
theorem subpage_read {h : Nat} :
    ∀ {k : Nat} (p : Page (h + k)) (i : Fin (2 ^ k)) (j : Nat), j < 2 ^ h →
    (subpage p i).read j = p.read (i.val * 2 ^ h + j) := by
  intro k
  induction k with
  | zero =>
    intro p i j _
    simp [subpage]
  | succ k ih =>
    intro p i j hj
    simp only [subpage]
    split_ifs with hlt
    · -- i.val < 2^k: descend into the left half
      -- IH: (p.left.subpage ⟨i.val, hlt⟩).read j = p.left.read (i.val * 2^h + j)
      rw [ih p.left ⟨i.val, hlt⟩ j hj]
      -- p.left.read x = p.read x for x < 2^(h+k) (read_left)
      exact read_left p (i.val * 2 ^ h + j) (index_lt_of_left hlt hj)
    · -- i.val ≥ 2^k: descend into the right half
      have hge  : 2 ^ k ≤ i.val := Nat.le_of_not_lt hlt
      have hsub : i.val - 2 ^ k < 2 ^ k := sub_lt_of_right hge i.isLt
      -- IH: (p.right.subpage ⟨i-2^k, hsub⟩).read j = p.right.read ((i-2^k)*2^h + j)
      rw [ih p.right ⟨i.val - 2 ^ k, hsub⟩ j hj]
      -- Need: p.right.read ((i-2^k)*2^h + j) = p.read (i.val * 2^h + j)
      -- Key: (i-2^k)*2^h + j + 2^(h+k) = i*2^h + j   (right_index_eq)
      -- Then: p.right.read y = p.read (y + 2^(h+k))   (read_right applied to y+2^(h+k))
      have h_idx := right_index_eq (h := h) hge j
      conv_rhs => rw [← h_idx]
      -- Goal: p.right.read ((i-2^k)*2^h + j) = p.read ((i-2^k)*2^h + j + 2^(h+k))
      rw [← read_right p ((i.val - 2 ^ k) * 2 ^ h + j + 2 ^ (h + k)) (Nat.le_add_left _ _)]
      -- Goal: p.right.read x = p.right.read (x + 2^(h+k) - 2^(h+k))
      simp

/-! ## Uniform fast path -/

/-- A uniform page yields uniform subpages at every index. -/
theorem subpage_uniform {h k : Nat} (b : UInt8) (i : Fin (2 ^ k)) :
    subpage (Page.uniform b : Page (h + k)) i = .uniform b := by
  induction k with
  | zero => simp [subpage]
  | succ k ih =>
    simp only [subpage]
    split_ifs with hlt
    · exact ih ⟨i.val, hlt⟩
    · have hge  : 2 ^ k ≤ i.val := Nat.le_of_not_lt hlt
      have hsub : i.val - 2 ^ k < 2 ^ k := sub_lt_of_right hge i.isLt
      exact ih ⟨i.val - 2 ^ k, hsub⟩

/-- A uniform page has nodeCount 1; each of its subpages is also uniform (nodeCount 1). -/
theorem subpage_nodeCount_uniform {h k : Nat} (b : UInt8) (i : Fin (2 ^ k)) :
    (subpage (Page.uniform b : Page (h + k)) i).nodeCount = 1 := by
  rw [subpage_uniform]; rfl

end Silmaril.Proofs.Machine.Page
