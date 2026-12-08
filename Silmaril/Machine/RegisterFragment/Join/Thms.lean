module

public import Silmaril.Machine.RegisterFragment.Join.Defs
public import Silmaril.Machine.RegisterFrame.Thms
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Set.Image
import Silmaril.Proofs.Machine.RegisterFragment.Join

/-!
# Meets and joins of register steps

* **Partial deterministic maps (extension order).** `PMap` is a meet-semilattice with bottom
  (instances in `Join/Defs`). `PMap.isLUB_join`: compatible maps have `PMap.join` as least upper
  bound; `PMap.compatible_iff_bddAbove`: two maps have an upper bound at all exactly when they
  are compatible.
* **Into UB-aware maps.** `PMap.toFlat_le_iff` (order embedding), `PMap.toFlat_inf` (meets
  preserved), `PMap.toFlat_join` (compatible joins preserved), and
  `PMap.toFlat_sup_eq_ub_iff`: the UB-aware join of two partial maps is UB exactly at the
  inputs where both are defined and disagree.
* **Into nondeterministic steps.** `PMap.toRel_le_iff`, `PMap.toRel_inf`, `PMap.toRel_join`:
  the same three, with joins as unions of alternatives.
* **Mapping results.** `FlatUB.map_mono`; `FlatUB.map_sup_le` (lax only);
  `FlatUB.map_sup_of_injective`; `FlatUB.map_sup_counterexample`: a non-injective map does not
  preserve the UB-aware join (two different results become UB, their images agree).
* **Framing.** `flatLift_sup`: framing a UB-aware register map preserves joins (each `put s` is
  injective). `relLift_sup`: framing a nondeterministic step preserves unions (any image
  does).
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

theorem toFlat_le_iff [DecidableEq β] {f g : PMap α β} : f.toFlat ≤ g.toFlat ↔ f ≤ g :=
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

theorem le_def [DecidableEq β] {x y : FlatUB β} : x ≤ y ↔ x = undef ∨ y = ub ∨ x = y :=
  Iff.rfl

theorem sup_def [DecidableEq β] (x y : FlatUB β) :
    x ⊔ y = if x = undef then y else if y = undef then x else if x = y then x else ub := rfl

theorem inf_def [DecidableEq β] (x y : FlatUB β) :
    x ⊓ y = if x = ub then y else if y = ub then x else if x = y then x else undef := rfl

theorem map_mono [DecidableEq β] [DecidableEq γ] (h : β → γ) {x y : FlatUB β}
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

/-- Framing a nondeterministic register step preserves unions of alternatives. -/
theorem relLift_sup {S R : Type u} (L : RegisterFrame S R) (f g : R → Set R) :
    L.liftM (f ⊔ g) = L.liftM f ⊔ L.liftM g :=
  Proofs.Machine.RegisterFragment.Join.relLift_sup L f g

/-- The nondeterministic join is the union of alternatives. -/
theorem rel_sup_apply {S R : Type u} (f g : S → Set R) (s : S) : (f ⊔ g) s = f s ∪ g s := rfl

end Silmaril.Machine.RegisterFragment
