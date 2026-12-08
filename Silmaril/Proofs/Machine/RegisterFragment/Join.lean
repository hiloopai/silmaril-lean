module

public import Silmaril.Machine.RegisterFragment.Join.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Image

/-!
# Proofs: extension order, flat-UB joins and unions

Restated in `Silmaril/Machine/RegisterFragment/Join/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.RegisterFragment.Join

open Silmaril.Machine
open Silmaril.Machine.RegisterFragment

universe u v

variable {α : Type u} {β : Type v}

/-! ## Partial maps -/

theorem le_join_left (f g : PMap α β) : f ≤ PMap.join f g := by
  intro x b h
  change (f x).or (g x) = some b
  rw [h]
  rfl

theorem le_join_right {f g : PMap α β} (hc : PMap.Compatible f g) : g ≤ PMap.join f g := by
  intro x b h
  change (f x).or (g x) = some b
  cases hf : f x with
  | none => simpa using h
  | some a => rw [hc x a b hf h]; rfl

theorem join_le {f g h : PMap α β} (hf : f ≤ h) (hg : g ≤ h) : PMap.join f g ≤ h := by
  intro x b hb
  change (f x).or (g x) = some b at hb
  cases e : f x with
  | none => rw [e] at hb; exact hg x b (by simpa using hb)
  | some a =>
    rw [e] at hb
    cases hb
    exact hf x _ e

theorem isLUB_join {f g : PMap α β} (hc : PMap.Compatible f g) :
    IsLUB {f, g} (PMap.join f g) := by
  refine ⟨?_, fun h hh => join_le (hh (Set.mem_insert _ _)) (hh (Set.mem_insert_of_mem _ rfl))⟩
  rintro k (rfl | rfl)
  · exact le_join_left _ _
  · exact le_join_right hc

theorem compatible_iff_bddAbove {f g : PMap α β} : PMap.Compatible f g ↔ BddAbove {f, g} := by
  constructor
  · intro hc
    exact ⟨_, (isLUB_join hc).1⟩
  · rintro ⟨h, hh⟩ x a b ha hb
    have h1 := hh (Set.mem_insert _ _) x a ha
    have h2 := hh (Set.mem_insert_of_mem _ rfl) x b hb
    exact Option.some.inj (h1.symm.trans h2)

/-! ## Into the flat UB order -/

theorem flat_le_def [DecidableEq β] {x y : FlatUB β} :
    x ≤ y ↔ x = FlatUB.undef ∨ y = FlatUB.ub ∨ x = y := Iff.rfl

theorem flat_sup_def [DecidableEq β] (x y : FlatUB β) : x ⊔ y = FlatUB.sup x y := rfl
theorem flat_inf_def [DecidableEq β] (x y : FlatUB β) : x ⊓ y = FlatUB.inf x y := rfl

theorem toFlat_le_iff [DecidableEq β] {f g : PMap α β} : f.toFlat ≤ g.toFlat ↔ f ≤ g := by
  constructor
  · intro h x b hb
    have := h x
    rw [flat_le_def] at this
    simp only [PMap.toFlat, hb, Option.map_some] at this
    rcases this with h1 | h1 | h1
    · cases h1
    · cases e : g x <;> rw [e] at h1 <;> cases h1
    · cases e : g x <;> rw [e] at h1 <;> cases h1
      rfl
  · intro h x
    rw [flat_le_def]
    cases e : f x with
    | none => exact .inl (by simp [PMap.toFlat, e, FlatUB.undef])
    | some b => exact .inr (.inr (by simp [PMap.toFlat, e, h x b e]))

theorem toFlat_inf [DecidableEq β] (f g : PMap α β) :
    (f ⊓ g).toFlat = f.toFlat ⊓ g.toFlat := by
  funext x
  change ((if f x = g x then f x else none).map UB.ok) = FlatUB.inf ((f x).map UB.ok)
    ((g x).map UB.ok)
  cases f x <;> cases g x <;> simp [FlatUB.inf, FlatUB.ub, FlatUB.undef]

theorem toFlat_join [DecidableEq β] {f g : PMap α β} (hc : PMap.Compatible f g) :
    (PMap.join f g).toFlat = f.toFlat ⊔ g.toFlat := by
  funext x
  change ((f x).or (g x)).map UB.ok = FlatUB.sup ((f x).map UB.ok) ((g x).map UB.ok)
  cases e : f x <;> cases e' : g x <;> simp [FlatUB.sup, FlatUB.undef]
  intro h
  exact absurd (hc x _ _ e e') h

theorem toFlat_sup_eq_ub_iff [DecidableEq β] (f g : PMap α β) (x : α) :
    (f.toFlat ⊔ g.toFlat) x = FlatUB.ub ↔
      ∃ a b, f x = some a ∧ g x = some b ∧ a ≠ b := by
  change FlatUB.sup ((f x).map UB.ok) ((g x).map UB.ok) = FlatUB.ub ↔ _
  cases f x <;> cases g x <;> simp [FlatUB.sup, FlatUB.undef, FlatUB.ub]

/-! ## Into nondeterministic steps -/

theorem toRel_le_iff {f g : PMap α β} : f.toRel ≤ g.toRel ↔ f ≤ g :=
  ⟨fun h x _ hb => h x hb, fun h x b hb => h x b hb⟩

theorem toRel_inf [DecidableEq β] (f g : PMap α β) : (f ⊓ g).toRel = f.toRel ⊓ g.toRel := by
  funext x
  ext b
  change (if f x = g x then f x else none) = some b ↔ f x = some b ∧ g x = some b
  split_ifs with h
  · rw [← h]
    simp
  · constructor
    · intro h'
      cases h'
    · rintro ⟨h1, h2⟩
      exact absurd (h1.trans h2.symm) h

theorem toRel_join {f g : PMap α β} (hc : PMap.Compatible f g) :
    (PMap.join f g).toRel = f.toRel ⊔ g.toRel := by
  funext x
  ext b
  change (f x).or (g x) = some b ↔ f x = some b ∨ g x = some b
  cases e : f x with
  | none => simp
  | some a =>
    constructor
    · intro h
      exact .inl (by simpa using h)
    · rintro (h | h)
      · simpa using h
      · rw [hc x a b e h]
        rfl

/-! ## Mapping results -/

variable {γ : Type v}

theorem map_mono [DecidableEq β] [DecidableEq γ] (h : β → γ) {x y : FlatUB β}
    (hxy : x ≤ y) : FlatUB.map h x ≤ FlatUB.map h y := by
  rw [flat_le_def] at hxy ⊢
  rcases hxy with e | e | e <;> subst e
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem map_sup_le [DecidableEq β] [DecidableEq γ] (h : β → γ) (x y : FlatUB β) :
    FlatUB.map h x ⊔ FlatUB.map h y ≤ FlatUB.map h (x ⊔ y) := by
  rw [flat_sup_def, flat_sup_def, flat_le_def]
  rcases x with _ | (a | _) <;> rcases y with _ | (b | _) <;>
    simp [FlatUB.sup, FlatUB.map, FlatUB.undef, FlatUB.ub]
  by_cases hab : a = b <;> by_cases hhab : h a = h b <;> simp_all

theorem map_sup_of_injective [DecidableEq β] [DecidableEq γ] {h : β → γ}
    (hh : Function.Injective h) (x y : FlatUB β) :
    FlatUB.map h (x ⊔ y) = FlatUB.map h x ⊔ FlatUB.map h y := by
  rw [flat_sup_def, flat_sup_def]
  rcases x with _ | (a | _) <;> rcases y with _ | (b | _) <;>
    simp [FlatUB.sup, FlatUB.map, FlatUB.undef, FlatUB.ub, hh.eq_iff]
  split_ifs <;> rfl

theorem map_sup_counterexample :
    FlatUB.map (fun _ : Bool => ()) (FlatUB.ok true ⊔ FlatUB.ok false) ≠
      FlatUB.map (fun _ : Bool => ()) (FlatUB.ok true) ⊔
        FlatUB.map (fun _ : Bool => ()) (FlatUB.ok false) := by
  decide

theorem flatLift_sup {S R : Type u} [DecidableEq S] [DecidableEq R] (L : RegisterFrame S R)
    (f g : R → FlatUB R) : flatLift L (f ⊔ g) = flatLift L f ⊔ flatLift L g := by
  funext s
  exact map_sup_of_injective (Function.LeftInverse.injective (L.get_put s)) _ _

theorem relLift_sup {S R : Type u} (L : RegisterFrame S R) (f g : R → Set R) :
    L.liftM (f ⊔ g) = L.liftM f ⊔ L.liftM g := by
  funext s
  exact Set.image_union _ _ _

end Silmaril.Proofs.Machine.RegisterFragment.Join
