module

public import Silmaril.Prelude.Page.Family.Defs

/-! # Page-family byte-rope theorems

## `FamilyTree` flatness and read agreement

`length_toBytes t = 2^h` and `get_eq_toBytes t i` (every position agrees
between direct access and the flat list) are the core flatness theorems.
`equiv_iff_toBytes_eq` is the **observational roundtrip**: tree structure is
irrelevant; only the byte content matters.

## `PageSeq` flatness and read agreement

`length_toBytes s = c * 2^h` and `get_eq_toBytes s i` for `PageSeq`, plus
`toBytes_flatten` showing that `toBytes s` decomposes as a flat join of per-page
lists.

## Proof strategy (family tree)

By structural induction on the tree.
- **leaf**: delegate to `PageLike.length_toList` / `PageLike.getElem_toList`.
- **node**: split the index `i.val < 2^h` vs. `2^h ≤ i.val` and use
  `List.getElem_append_left` / `List.getElem_append_right` respectively,
  then apply the induction hypothesis.

## Proof strategy (uniform flatten)

`length_flatten_ofFn_uniform` and `getElem_flatten_ofFn_uniform` are proved by
induction on the number of chunks `c`. The induction is universally
quantified over the chunk function `f` so the induction hypothesis applies
to the tail function.
-/

@[expose] public section

namespace Silmaril

universe u
variable {P : Nat → Type u} [PageFamily P]

namespace FamilyTree

/-! ### `toBytes` structural equations -/

/-- `toBytes` of a leaf is `PageLike.toList` of its page. -/
@[simp]
theorem toBytes_leaf {h : Nat} (p : P h) :
    toBytes (leaf p) = PageLike.toList p := rfl

/-- `toBytes` of a node is the concatenation of its children's bytes. -/
@[simp]
theorem toBytes_node {h : Nat} (l r : FamilyTree P h) :
    toBytes (node l r) = toBytes l ++ toBytes r := rfl

/-! ### Flatness -/

/-- A tree of height `h` flattens to exactly `2^h` bytes. -/
theorem length_toBytes {h : Nat} (t : FamilyTree P h) : (toBytes t).length = 2^h := by
  induction t with
  | leaf p => simp [PageLike.length_toList]
  | node l r ihl ihr =>
    simp [List.length_append, ihl, ihr]
    rw [Nat.pow_succ]; omega

/-! ### Read agreement -/

/-- Direct access and the flat list agree at every position.

For a leaf, this is `PageLike.getElem_toList`. For a node, the index is
routed to the left or right child and the induction hypothesis applied. -/
theorem get_eq_toBytes {h : Nat} (t : FamilyTree P h) : ∀ (i : Fin (2^h)),
    (toBytes t)[i.val]'(by rw [length_toBytes]; exact i.isLt) = get t i := by
  induction t with
  | leaf p =>
    intro i
    simp only [toBytes_leaf, get]
    exact PageLike.getElem_toList p i
  | @node h' l r ihl ihr =>
    intro i
    simp only [toBytes_node, get]
    have hlen_l : (toBytes l).length = 2^h' := length_toBytes l
    have hpow : 2^(h'+1) = 2^h' + 2^h' := by rw [Nat.pow_succ]; omega
    have hi : i.val < 2^h' + 2^h' := by omega
    by_cases hlt : i.val < 2^h'
    · -- i.val < 2^h': access left child
      rw [dif_pos hlt, List.getElem_append_left (by rw [hlen_l]; exact hlt)]
      exact ihl ⟨i.val, hlt⟩
    · -- i.val ≥ 2^h': access right child
      have hge : 2^h' ≤ i.val := Nat.le_of_not_lt hlt
      have hsub : i.val - 2^h' < 2^h' := by omega
      rw [dif_neg hlt, List.getElem_append_right (by rw [hlen_l]; exact hge), hlen_l]
      exact ihr ⟨i.val - 2^h', hsub⟩

/-! ### Observational roundtrip -/

/-- Observational equivalence is equivalent to `toBytes` equality.

The **roundtrip**: two trees are `Equiv` if and only if their flat
denotations agree. Tree structure (how leaves are split into nodes) is
irrelevant; only the byte content matters. -/
theorem equiv_iff_toBytes_eq {h : Nat} {t₁ t₂ : FamilyTree P h} :
    Equiv t₁ t₂ ↔ toBytes t₁ = toBytes t₂ := by
  constructor
  · intro heq
    apply List.ext_getElem (by simp [length_toBytes])
    intro k hk1 hk2
    have hk' : k < 2^h := by have := length_toBytes t₁; omega
    -- simp uses defeq matching, so the proof-term in get_eq_toBytes' bound unifies
    -- with hk1/hk2 from List.ext_getElem via List.getElem proof irrelevance
    simp only [get_eq_toBytes t₁ ⟨k, hk'⟩, get_eq_toBytes t₂ ⟨k, hk'⟩]
    exact heq ⟨k, hk'⟩
  · intro heq i
    -- ← get_eq_toBytes rewrites `get t i` to `(toBytes t)[i.val]'(...)` in goal
    rw [← get_eq_toBytes t₁ i, ← get_eq_toBytes t₂ i]
    simp only [heq]

end FamilyTree

namespace PageSeq

/-! ## Helper lemmas: uniform-length flatten indexing -/

/-- Length of a flat join of uniform-length lists.

Proved by induction on `c`, universally quantified over `f` and `hlen`
so the induction hypothesis applies to the tail function. -/
private theorem length_flatten_ofFn_uniform {n : Nat} : ∀ {c : Nat}
    (f : Fin c → List UInt8)
    (hlen : ∀ i, (f i).length = n),
    (List.flatten (List.ofFn f)).length = c * n := by
  intro c
  induction c with
  | zero => intro f hlen; simp [List.ofFn_zero]
  | succ c ih =>
    intro f hlen
    -- Use Fin.succ so the tail function matches what List.ofFn_succ produces internally
    rw [List.ofFn_succ, List.flatten_cons, List.length_append,
        hlen ⟨0, Nat.succ_pos c⟩, ih (fun i => f i.succ) (fun i => hlen i.succ)]
    omega

/-- Element access in a flat join of uniform-length lists.

Byte `k` in `flatten (ofFn f)` equals byte `k % n` of chunk `k / n`.

Proved by induction on `c`, universally quantified over `f`, `hlen`, and `k`
so the induction hypothesis can be applied to the tail and to the adjusted
index `k - n`.

**Key arithmetic**: in the right-branch case,
`k / n = (k - n) / n + 1` and `k % n = (k - n) % n`
(proved via `Nat.add_div_right` and `Nat.add_mod_right` applied to
`k = (k - n) + n`). -/
private theorem getElem_flatten_ofFn_uniform {n : Nat} (hn : 0 < n) :
    ∀ {c : Nat}
    (f : Fin c → List UInt8)
    (hlen : ∀ i, (f i).length = n)
    {k : Nat} (hk : k < c * n),
    (List.flatten (List.ofFn f))[k]'
        (by rw [length_flatten_ofFn_uniform f hlen]; exact hk) =
    (f ⟨k / n, (Nat.div_lt_iff_lt_mul hn).mpr hk⟩)[k % n]'
        (by rw [hlen]; exact Nat.mod_lt _ hn) := by
  intro c
  induction c with
  | zero =>
    intro f hlen k hk
    exact absurd hk (Nat.not_lt_zero _)
  | succ c ih =>
    intro f hlen k hk
    rw [List.ofFn_succ]
    simp only [List.flatten_cons]
    by_cases hlt : k < n
    · -- k is in the first chunk f 0
      rw [List.getElem_append_left (by rw [hlen ⟨0, Nat.succ_pos c⟩]; exact hlt)]
      -- k / n = 0 and k % n = k (since k < n)
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    · -- k is in one of the later chunks
      have hge : n ≤ k := Nat.le_of_not_lt hlt
      have hk' : k - n < c * n := by
        have := hk; rw [Nat.succ_mul] at this; omega
      rw [List.getElem_append_right (by rw [hlen ⟨0, Nat.succ_pos c⟩]; exact hge)]
      rw [hlen ⟨0, Nat.succ_pos c⟩]
      -- Apply IH to the tail (Fin.succ matches List.ofFn_succ's internal Fin.succ)
      rw [ih (fun i => f i.succ) (fun i => hlen i.succ) hk']
      -- Arithmetic: k / n = (k - n) / n + 1 and k % n = (k - n) % n
      have hdiv : k / n = (k - n) / n + 1 := by
        have hk_eq : k = k - n + n := (Nat.sub_add_cancel hge).symm
        rw [hk_eq, Nat.add_div_right _ hn]
      have hmod : k % n = (k - n) % n := by
        have hk_eq : k = k - n + n := (Nat.sub_add_cancel hge).symm
        rw [hk_eq, Nat.add_mod_right]
      -- Rewrite (k-n)/n+1 → k/n and (k-n)%n → k%n
      simp only [← hdiv, ← hmod]

/-! ### `PageSeq` flatness -/

/-- A page sequence of `c` height-`h` pages flattens to exactly `c * 2^h` bytes. -/
theorem length_toBytes {h c : Nat} (s : PageSeq P h c) :
    (toBytes s).length = c * 2^h :=
  length_flatten_ofFn_uniform (fun i => PageLike.toList (s.pages i))
    (fun i => PageLike.length_toList (s.pages i))

/-! ### Read agreement -/

/-- Direct quotient-remainder access and the flat list agree at every position.

For byte `i`, the quotient `⌊i / 2^h⌋` selects the page and the remainder
`i mod 2^h` selects the byte within that page. -/
theorem get_eq_toBytes {h c : Nat} (s : PageSeq P h c) (i : Fin (c * 2^h)) :
    (toBytes s)[i.val]'(by rw [length_toBytes]; exact i.isLt) = get s i := by
  simp only [toBytes, get]
  rw [getElem_flatten_ofFn_uniform (Nat.two_pow_pos h)
        (fun j => PageLike.toList (s.pages j))
        (fun j => PageLike.length_toList (s.pages j))
        i.isLt]
  exact PageLike.getElem_toList (s.pages _) ⟨_, _⟩

/-! ### Join decomposition -/

/-- `toBytes s` decomposes as a flat join of the per-page `PageLike.toList` lists in
page order. This is the bridge to block-structured byte interfaces that work
with `List.flatten`. -/
theorem toBytes_flatten {h c : Nat} (s : PageSeq P h c) :
    toBytes s = List.flatten (List.ofFn (fun i => PageLike.toList (s.pages i))) := rfl

end PageSeq

end Silmaril
