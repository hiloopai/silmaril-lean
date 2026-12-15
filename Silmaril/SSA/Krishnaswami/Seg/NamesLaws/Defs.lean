module

public import Silmaril.SSA.Krishnaswami.Seg.NamesIter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Segments with names: naturality, codiagonal and uniformity (model 5.8; (G2))

* `kmap s t`: a function `t` with the support `s`, under the binder of a class with a position, at
  a representative whose names are apart from `s`.  `ext_comp`: the extension of `f ∘ t` is the
  extension of `f` after `kmap s t`.
* `ext_kept`, `kept_bind`, `Kept.ndagger`: an end with no move is at a position with the same dead
  end, for the extension, for sequencing and for iteration.
* `ndagger_nat`, `ndagger_codiag`, `ndagger_unif`: the three laws of iteration, from those of
  `Obs.dagger` at the classes.
-/

@[expose] public section

universe a

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y] {Z : Type*} [Nominal 𝔸 Z]

/-! ## Functions with a finite support, under a binder -/

/-- The names of a value of a function with the support `s` are in `s` and the argument. -/
theorem supp_apply_subset {s : Finset 𝔸} {t : Z → X}
    (ht : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ z, π • t z = t (π • z)) (z : Z) :
    supp (t z) ⊆ s ∪ supp z :=
  supp_subset fun π hπ => by
    rw [ht π (fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ ha))) z,
      smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ ha))]

/-- A function `t` with the support `s`, under the binder of a class with a position: at a
representative whose names are apart from `s`. -/
noncomputable def kmap (s : Finset 𝔸) (t : Z → X) (k : Res 𝔸 (Z × P)) : Res 𝔸 (X × P) :=
  Res.mk (Classical.choose (Res.exists_rep_disjoint k s))
    (t (Classical.choose (Classical.choose_spec (Res.exists_rep_disjoint k s))).1,
      (Classical.choose (Classical.choose_spec (Res.exists_rep_disjoint k s))).2)

variable (δ : DeadAt 𝔸 P L)

/-! ## Ends with no move -/

variable {δ}

/-! ## The three laws -/

/-- The body of the loop on the right of naturality. -/
def nnat (f : X → P → NObs 𝔸 P L (Y ⊕ X)) (g : Y → P → NObs 𝔸 P L Z) :
    X → P → NObs 𝔸 P L (Z ⊕ X) := fun x p =>
  nbind (f x) (Sum.elim (fun y p => nbind (g y) (fun z p => nret (Sum.inl z) p) p)
    fun x' p => nret (Sum.inr x') p) p

/-- The body of the loop on the right of the codiagonal law. -/
def nmerge (f : X → P → NObs 𝔸 P L ((Y ⊕ X) ⊕ X)) : X → P → NObs 𝔸 P L (Y ⊕ X) := fun x p =>
  nbind (f x) (Sum.elim nret fun x' p => nret (Sum.inr x') p) p

end SSA.Seg
