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
    have hlen_l : (toBytes l).length = 2^h' := length_toBytes l
    have hpow : 2^(h'+1) = 2^h' + 2^h' := by rw [Nat.pow_succ]; omega
    simp only [toBytes_node]
    by_cases hlt : i.val < 2^h'
    · -- i.val < 2^h': left child
      -- get (node l r) i = get l ⟨i.val, hlt⟩ via dite_eq_left
      have hget : get (node l r) i = get l ⟨i.val, hlt⟩ := by
        simp only [get, dite_eq_left hlt]
      rw [hget, ← ihl ⟨i.val, hlt⟩,
          List.getElem_append_left (by rw [hlen_l]; exact hlt)]
    · -- i.val ≥ 2^h': right child
      have hge : 2^h' ≤ i.val := Nat.le_of_not_lt hlt
      have hsub : i.val - 2^h' < 2^h' := by omega
      -- get (node l r) i = get r ⟨i.val - 2^h', hsub⟩ via dite_eq_right
      -- The dite else-branch uses an internal omega proof; Fin.ext rfl equates the Fins.
      have hget : get (node l r) i = get r ⟨i.val - 2^h', hsub⟩ := by
        simp only [get, dite_eq_right hlt]
      rw [hget, ← ihr ⟨i.val - 2^h', hsub⟩]
      -- Goal: (toBytes l ++ toBytes r)[i.val]'(bound) = (toBytes r)[i.val - 2^h']'(bound2)
      -- getElem_append_right shifts the index; hlen_l rewrites the offset.
      simp only [List.getElem_append_right (by rw [hlen_l]; exact hge), hlen_l]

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
    (_ : ∀ i, (f i).length = n),
    (List.flatten (List.ofFn f)).length = c * n := by
  intro c
  induction c with
  | zero => intro f _; simp [List.ofFn_zero]
  | succ c ih =>
    intro f hlen
    -- List.ofFn_succ uses `f 0` (Fin zero), not `f ⟨0, _⟩`; use `hlen 0` to match.
    rw [List.ofFn_succ, List.flatten_cons, List.length_append,
        hlen 0, ih (fun i => f i.succ) (fun i => hlen i.succ),
        Nat.succ_mul]
    omega

/-- Element access in a flat join of uniform-length lists (Option form).

Proved via `Option`-indexed getElem to avoid dependent-bound motive failures
that arise when rewriting under `'(by ...)` in the standard form.
The `'`-bounded form below (`getElem_flatten_ofFn_uniform`) is lifted from
this via `List.getElem?_eq_getElem` and `Option.some.inj`. -/
private theorem getElem?_flatten_ofFn_uniform {n : Nat} (hn : 0 < n) : ∀ {c : Nat}
    (f : Fin c → List UInt8)
    (_ : ∀ i, (f i).length = n)
    {k : Nat} (hk : k < c * n),
    (List.flatten (List.ofFn f))[k]? =
    (f ⟨k / n, (Nat.div_lt_iff_lt_mul hn).mpr hk⟩)[k % n]? := by
  intro c
  induction c with
  | zero => intro f _ k hk; omega
  | succ c ih =>
    intro f hlen k hk
    simp only [List.ofFn_succ, List.flatten_cons]
    by_cases hlt : k < n
    · -- k is in the first chunk f 0
      rw [List.getElem?_append_left (by rw [hlen 0]; exact hlt)]
      -- k/n = 0 and k%n = k; the residual Fin proof-irrelevance step closes by rfl
      simp only [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      rfl
    · -- k is in one of the later chunks
      have hge : n ≤ k := Nat.le_of_not_lt hlt
      have hk' : k - n < c * n := by
        have := hk; rw [Nat.succ_mul] at this; omega
      -- Arithmetic: k / n = (k - n) / n + 1 and k % n = (k - n) % n
      have hdiv : k / n = (k - n) / n + 1 :=
        calc k / n = (k - n + n) / n := by rw [Nat.sub_add_cancel hge]
          _ = (k - n) / n + 1 := Nat.add_div_right _ hn
      have hmod : k % n = (k - n) % n :=
        calc k % n = (k - n + n) % n := by rw [Nat.sub_add_cancel hge]
          _ = (k - n) % n := Nat.add_mod_right _ _
      -- No dependent-bound issues: Option indices are plain Nats
      rw [List.getElem?_append_right (by rw [hlen 0]; exact hge), hlen 0,
          ih (fun i => f i.succ) (fun i => hlen i.succ) hk']
      congr 1
      · exact congrArg f (Fin.ext hdiv.symm)
      · exact hmod.symm

/-- Element access in a flat join of uniform-length lists (bounded form).

Lifted from `getElem?_flatten_ofFn_uniform` to avoid all dependent-bound
motive issues. -/
private theorem getElem_flatten_ofFn_uniform {n : Nat} (hn : 0 < n) :
    ∀ {c : Nat}
    (f : Fin c → List UInt8)
    (hlen : ∀ i, (f i).length = n)
    {k : Nat} (hk : k < c * n),
    (List.flatten (List.ofFn f))[k]'
        (by rw [length_flatten_ofFn_uniform f hlen]; exact hk) =
    (f ⟨k / n, (Nat.div_lt_iff_lt_mul hn).mpr hk⟩)[k % n]'
        (by rw [hlen]; exact Nat.mod_lt _ hn) := by
  intro c f hlen k hk
  have h? := getElem?_flatten_ofFn_uniform hn f hlen hk
  rw [List.getElem?_eq_getElem (by rw [length_flatten_ofFn_uniform f hlen]; exact hk),
      List.getElem?_eq_getElem (by rw [hlen]; exact Nat.mod_lt _ hn)] at h?
  exact Option.some.inj h?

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
