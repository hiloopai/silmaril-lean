module

public import Silmaril.Machine.RegisterFragment.Join.Defs
public import Silmaril.Machine.RegisterFrame.Thms
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Set.Image
import Silmaril.Proofs.Machine.RegisterFragment.Join

/-!
# Meets and joins of register steps

* **Partial maps (extension order).** `PMap` is a meet-semilattice with bottom (instances in
  `Join/Defs`). `PMap.isLUB_join`: compatible maps have `PMap.join` as least upper bound;
  `PMap.compatible_iff_bddAbove`: two maps have an upper bound at all exactly when they are
  compatible. On opcode tables this is the whole-opcode conflict.
* **The flat UB order.** `FlatUB.le_def`, `bot_eq_undef`, `top_eq_ub`, `ok_le_ok`, …;
  `FlatUB.ok_sup_ok` (a pointwise conflict is `ub`), `ok_inf_ok`, and the simp lemmas for `undef`
  and `ub` on either side. Interoperability with `Silmaril.UB` and `Option`: `ofUB_ok`, `ofUB_ub`,
  `ofUB_eq_ub_iff` (`ub` exactly on `IsUB`), `ofUB_ne_undef`, `equivOptionUB_ofUB`, `map_ofUB`.
* **Into UB-aware maps.** `PMap.toFlat_le_iff` (order embedding), `PMap.toFlat_inf` (meets
  preserved), `PMap.toFlat_join` (compatible joins preserved), and
  `PMap.toFlat_sup_eq_ub_iff`: the UB-aware join of two partial maps is UB exactly at the
  inputs where both are specified and disagree.
* **Into nondeterministic steps.** `PMap.toRel_le_iff`, `PMap.toRel_inf`, `PMap.toRel_join`:
  the same three, with joins as unions of alternatives.
* **Mapping results.** `FlatUB.map_mono`; `FlatUB.map_sup_le` (lax only);
  `FlatUB.map_sup_of_injective`; `FlatUB.map_sup_counterexample`: a non-injective map does not
  preserve the UB-aware join (two different results become UB, their images agree).
* **Framing.** `flatLift_sup`, `flatLiftOption_sup`: framing a UB-aware register map, with or
  without blocked results, preserves joins (each `put s` is injective). `relLift_sup`: framing a
  nondeterministic step preserves unions (any image does).
-/

@[expose] public section

namespace Silmaril.Machine.RegisterFragment

universe u v

variable {α : Type u} {β : Type v}

namespace PMap

theorem le_join_left (f g : PMap α β) : f ≤ join f g :=
  Proofs.Machine.RegisterFragment.Join.le_join_left f g

theorem le_join_right {f g : PMap α β} (hc : Compatible f g) : g ≤ join f g :=
  Proofs.Machine.RegisterFragment.Join.le_join_right hc

theorem join_le {f g h : PMap α β} (hf : f ≤ h) (hg : g ≤ h) : join f g ≤ h :=
  Proofs.Machine.RegisterFragment.Join.join_le hf hg

/-- Compatible partial maps have their join as least upper bound. -/
theorem isLUB_join {f g : PMap α β} (hc : Compatible f g) : IsLUB {f, g} (join f g) :=
  Proofs.Machine.RegisterFragment.Join.isLUB_join hc

/-- Two partial maps have an upper bound exactly when they are compatible. -/
theorem compatible_iff_bddAbove {f g : PMap α β} : Compatible f g ↔ BddAbove {f, g} :=
  Proofs.Machine.RegisterFragment.Join.compatible_iff_bddAbove

theorem toFlat_le_iff {f g : PMap α β} : f.toFlat ≤ g.toFlat ↔ f ≤ g :=
  Proofs.Machine.RegisterFragment.Join.toFlat_le_iff

theorem toFlat_inf [DecidableEq β] (f g : PMap α β) : (f ⊓ g).toFlat = f.toFlat ⊓ g.toFlat :=
  Proofs.Machine.RegisterFragment.Join.toFlat_inf f g

theorem toFlat_join [DecidableEq β] {f g : PMap α β} (hc : Compatible f g) :
    (join f g).toFlat = f.toFlat ⊔ g.toFlat :=
  Proofs.Machine.RegisterFragment.Join.toFlat_join hc

/-- The UB-aware join of two partial maps is UB exactly where both are defined and disagree. -/
theorem toFlat_sup_eq_ub_iff [DecidableEq β] (f g : PMap α β) (x : α) :
    (f.toFlat ⊔ g.toFlat) x = FlatUB.ub ↔ ∃ a b, f x = some a ∧ g x = some b ∧ a ≠ b :=
  Proofs.Machine.RegisterFragment.Join.toFlat_sup_eq_ub_iff f g x

theorem toRel_le_iff {f g : PMap α β} : f.toRel ≤ g.toRel ↔ f ≤ g :=
  Proofs.Machine.RegisterFragment.Join.toRel_le_iff

theorem toRel_inf [DecidableEq β] (f g : PMap α β) : (f ⊓ g).toRel = f.toRel ⊓ g.toRel :=
  Proofs.Machine.RegisterFragment.Join.toRel_inf f g

theorem toRel_join {f g : PMap α β} (hc : Compatible f g) :
    (join f g).toRel = f.toRel ⊔ g.toRel :=
  Proofs.Machine.RegisterFragment.Join.toRel_join hc

end PMap

namespace FlatUB

variable {γ : Type v}

theorem le_def {x y : FlatUB β} : x ≤ y ↔ x = undef ∨ y = ub ∨ x = y :=
  Iff.rfl

@[simp] theorem bot_eq_undef : (⊥ : FlatUB β) = undef := rfl
@[simp] theorem top_eq_ub : (⊤ : FlatUB β) = ub := rfl
@[simp] theorem undef_le (x : FlatUB β) : undef ≤ x := .inl rfl
@[simp] theorem le_ub (x : FlatUB β) : x ≤ ub := .inr (.inl rfl)
@[simp] theorem ok_le_ok {a b : β} : ok a ≤ ok b ↔ a = b := by simp [le_def]
@[simp] theorem ok_le_undef {a : β} : ¬ ok a ≤ undef := by simp [le_def]
@[simp] theorem ub_le_ok {b : β} : ¬ (ub : FlatUB β) ≤ ok b := by simp [le_def]

section Lattice

variable [DecidableEq β]

@[simp] theorem undef_sup (x : FlatUB β) : undef ⊔ x = x := rfl
@[simp] theorem sup_undef (x : FlatUB β) : x ⊔ undef = x := by
  cases x <;> rfl
@[simp] theorem ub_sup (x : FlatUB β) : ub ⊔ x = ub := by
  cases x <;> rfl
@[simp] theorem sup_ub (x : FlatUB β) : x ⊔ ub = ub := by
  cases x <;> rfl
/-- Two results join to themselves if equal, to UB otherwise. -/
theorem ok_sup_ok (a b : β) : (ok a : FlatUB β) ⊔ ok b = if a = b then ok a else ub := by
  show sup _ _ = _
  by_cases h : a = b <;> simp [sup, h]

@[simp] theorem ub_inf (x : FlatUB β) : ub ⊓ x = x := rfl
@[simp] theorem inf_ub (x : FlatUB β) : x ⊓ ub = x := by
  cases x <;> rfl
@[simp] theorem undef_inf (x : FlatUB β) : undef ⊓ x = undef := by
  cases x <;> rfl
@[simp] theorem inf_undef (x : FlatUB β) : x ⊓ undef = undef := by
  cases x <;> rfl
/-- Two results meet to themselves if equal, to unspecified otherwise. -/
theorem ok_inf_ok (a b : β) : (ok a : FlatUB β) ⊓ ok b = if a = b then ok a else undef := by
  show inf _ _ = _
  by_cases h : a = b <;> simp [inf, h]

end Lattice

/-! ## Interoperability with `Silmaril.UB` and `Option` -/

@[simp] theorem ofUB_ok (b : β) : ofUB (.ok b) = ok b := rfl
@[simp] theorem ofUB_ub : ofUB (.ub : UB β) = ub := rfl
@[simp] theorem ofOption_none : ofOption (none : Option β) = undef := rfl
@[simp] theorem ofOption_some (b : β) : ofOption (some b) = ok b := rfl
@[simp] theorem equivOptionUB_ofUB (x : UB β) : equivOptionUB (ofUB x) = some x := by
  cases x <;> rfl
@[simp] theorem equivOptionUB_undef : equivOptionUB (undef : FlatUB β) = none := rfl
@[simp] theorem equivOptionUB_symm_some (x : UB β) : equivOptionUB.symm (some x) = ofUB x := rfl

/-- `ofUB x` is `ub` exactly when `x` is UB in the sense of `Silmaril.IsUB`. -/
theorem ofUB_eq_ub_iff {x : UB β} : ofUB x = ub ↔ IsUB x := by
  cases x <;> simp [ofUB, UB.isUB_iff]

/-- A UB-tagged outcome is always specified. -/
@[simp] theorem ofUB_ne_undef (x : UB β) : ofUB x ≠ undef := by
  cases x <;> nofun

@[simp] theorem map_ofUB (h : β → γ) (x : UB β) : map h (ofUB x) = ofUB (x.map h) := by
  cases x <;> rfl
@[simp] theorem map_ok (h : β → γ) (b : β) : map h (ok b) = ok (h b) := rfl
@[simp] theorem map_undef (h : β → γ) : map h (undef : FlatUB β) = undef := rfl
@[simp] theorem map_ub (h : β → γ) : map h (ub : FlatUB β) = ub := rfl

theorem sup_def [DecidableEq β] (x y : FlatUB β) :
    x ⊔ y = if x = undef then y else if y = undef then x else if x = y then x else ub := rfl

theorem inf_def [DecidableEq β] (x y : FlatUB β) :
    x ⊓ y = if x = ub then y else if y = ub then x else if x = y then x else undef := rfl

theorem map_mono (h : β → γ) {x y : FlatUB β}
    (hxy : x ≤ y) : map h x ≤ map h y :=
  Proofs.Machine.RegisterFragment.Join.map_mono h hxy

/-- Mapping results preserves the UB-aware join only laxly. -/
theorem map_sup_le [DecidableEq β] [DecidableEq γ] (h : β → γ) (x y : FlatUB β) :
    map h x ⊔ map h y ≤ map h (x ⊔ y) :=
  Proofs.Machine.RegisterFragment.Join.map_sup_le h x y

theorem map_sup_of_injective [DecidableEq β] [DecidableEq γ] {h : β → γ}
    (hh : Function.Injective h) (x y : FlatUB β) : map h (x ⊔ y) = map h x ⊔ map h y :=
  Proofs.Machine.RegisterFragment.Join.map_sup_of_injective hh x y

/-- A non-injective map of results does not preserve the UB-aware join. -/
theorem map_sup_counterexample :
    map (fun _ : Bool => ()) (ok true ⊔ ok false) ≠
      map (fun _ : Bool => ()) (ok true) ⊔ map (fun _ : Bool => ()) (ok false) :=
  Proofs.Machine.RegisterFragment.Join.map_sup_counterexample

end FlatUB

/-- Framing a UB-aware register map preserves joins. -/
theorem flatLift_sup {S R : Type u} [DecidableEq S] [DecidableEq R] (L : RegisterFrame S R)
    (f g : R → FlatUB R) : flatLift L (f ⊔ g) = flatLift L f ⊔ flatLift L g :=
  Proofs.Machine.RegisterFragment.Join.flatLift_sup L f g

/-- Framing a UB-aware register step with blocked results preserves joins. -/
theorem flatLiftOption_sup {S R : Type u} [DecidableEq S] [DecidableEq R]
    (L : RegisterFrame S R) (f g : R → FlatUB (Option R)) :
    flatLiftOption L (f ⊔ g) = flatLiftOption L f ⊔ flatLiftOption L g :=
  Proofs.Machine.RegisterFragment.Join.flatLiftOption_sup L f g

/-- Framing a nondeterministic register step preserves unions of alternatives. -/
theorem relLift_sup {S R : Type u} (L : RegisterFrame S R) (f g : R → Set R) :
    L.liftM (f ⊔ g) = L.liftM f ⊔ L.liftM g :=
  Proofs.Machine.RegisterFragment.Join.relLift_sup L f g

/-- The nondeterministic join is the union of alternatives. -/
theorem rel_sup_apply {S R : Type u} (f g : S → Set R) (s : S) : (f ⊔ g) s = f s ∪ g s := rfl

end Silmaril.Machine.RegisterFragment
