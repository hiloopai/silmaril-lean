module

public import Silmaril.Prelude.PossibleString.Footprint.Point.Defs
public import Silmaril.Prelude.PossibleString.Footprint.Thms
import Silmaril.Proofs.Prelude.PossibleString.FootprintPoint

/-!
# Footprints of set-valued points: theorems

* Support: `ofSupport` is monotone, sends `empty` to `⊥`, `singleton i x` to
  `single i` and `pointSup` to `⊔`; it is finite exactly when the point has finite
  support.
* Restrict and erase: `ofSupport_restrict` and `ofSupport_erase` compute the support,
  `restrict_restrict` and `erase_erase` compose scopes, and a point is the join of
  its restriction and erasure (`pointSup_restrict_erase`). Restricting to the actual
  support changes nothing (`restrict_ofSupport`).
* Overwrite and patch: the cell laws (`overwrite_apply_of_mem`, `patch_apply_of_eq_empty`, …),
  supports (`ofSupport_overwrite`, `ofSupport_patch`), and the difference between the two at
  holes (`overwrite_apply_hole`, `patch_apply_of_eq_empty`). An overwrite is a patch
  of the restricted source onto the erased target (`overwrite_eq_patch`).
* Agreement: `agreeOn_iff_restrict_eq`, and an overwrite agrees with its source inside
  the scope and with its target outside.
* Determinism is preserved by every operation.
-/

public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.Proofs.Prelude.PossibleString.FootprintPoint

universe u

variable {α : Type u} {p q r : Point α} {s t : Footprint} {i : Nat} {x : α}

/-! ## Actual support -/

@[simp] theorem mem_ofSupport : i ∈ ofSupport p ↔ (p i).Nonempty := Iff.rfl

theorem not_mem_ofSupport : i ∉ ofSupport p ↔ p i = ∅ := Set.not_nonempty_iff_eq_empty

theorem cells_ofSupport (p : Point α) : (ofSupport p).cells = support p := rfl

theorem ofSupport_mono (h : p ≤ q) : ofSupport p ≤ ofSupport q :=
  fun _ hi => hi.mono (h _)

@[simp] theorem ofSupport_empty : ofSupport (empty : Point α) = ⊥ := by
  ext i; simp

@[simp] theorem ofSupport_singleton (j : Nat) (x : α) : ofSupport (singleton j x) = single j := by
  ext i; by_cases h : j = i <;> simp [singleton, h, eq_comm]

@[simp] theorem ofSupport_pointSup (p q : Point α) :
    ofSupport (pointSup p q) = ofSupport p ⊔ ofSupport q := by
  ext i; simp [Set.union_nonempty]

theorem ofSupport_pointInf_le (p q : Point α) :
    ofSupport (pointInf p q) ≤ ofSupport p ⊓ ofSupport q :=
  fun _ ⟨x, hp, hq⟩ => ⟨⟨x, hp⟩, ⟨x, hq⟩⟩

theorem finite_ofSupport_iff : (ofSupport p).Finite ↔ FiniteSupport p := Iff.rfl

/-! ## Restrict and erase -/

theorem restrict_apply_of_mem (h : i ∈ s) (p : Point α) : s.restrict p i = p i := by
  ext x; simp [restrict, h]

theorem restrict_apply_of_not_mem (h : i ∉ s) (p : Point α) : s.restrict p i = ∅ := by
  ext x; simp [restrict, h]

theorem erase_apply_of_mem (h : i ∈ s) (p : Point α) : s.erase p i = ∅ := by
  ext x; simp [erase, h]

theorem erase_apply_of_not_mem (h : i ∉ s) (p : Point α) : s.erase p i = p i := by
  ext x; simp [erase, h]

@[simp] theorem ofSupport_restrict (s : Footprint) (p : Point α) :
    ofSupport (s.restrict p) = s ⊓ ofSupport p := by
  ext i; by_cases h : i ∈ s <;> simp [restrict_apply_of_mem, restrict_apply_of_not_mem, h]

@[simp] theorem ofSupport_erase (s : Footprint) (p : Point α) :
    ofSupport (s.erase p) = ofSupport p \ s := by
  ext i; by_cases h : i ∈ s <;> simp [erase_apply_of_mem, erase_apply_of_not_mem, h]

theorem erase_eq_restrict_compl (s : Footprint) (p : Point α) : s.erase p = sᶜ.restrict p := rfl

theorem restrict_le (s : Footprint) (p : Point α) : s.restrict p ≤ p := fun _ _ hx => hx.2

theorem erase_le (s : Footprint) (p : Point α) : s.erase p ≤ p := fun _ _ hx => hx.2

theorem restrict_mono (hst : s ≤ t) (hpq : p ≤ q) : s.restrict p ≤ t.restrict q :=
  fun _ _ hx => ⟨hst hx.1, hpq _ hx.2⟩

theorem restrict_restrict (s t : Footprint) (p : Point α) :
    s.restrict (t.restrict p) = (s ⊓ t).restrict p := by
  funext i; ext x; simp [restrict, and_assoc]

theorem erase_erase (s t : Footprint) (p : Point α) :
    s.erase (t.erase p) = (s ⊔ t).erase p := by
  funext i; ext x; simp [erase, and_assoc]

@[simp] theorem restrict_top (p : Point α) : (⊤ : Footprint).restrict p = p := by
  funext i; ext x; simp [restrict]

@[simp] theorem restrict_bot (p : Point α) : (⊥ : Footprint).restrict p = empty := by
  funext i; ext x; simp [restrict]

@[simp] theorem erase_bot (p : Point α) : (⊥ : Footprint).erase p = p := by
  funext i; ext x; simp [erase]

@[simp] theorem erase_top (p : Point α) : (⊤ : Footprint).erase p = empty := by
  funext i; ext x; simp [erase]

/-- A point is the join of its part inside a scope and its part outside. -/
theorem pointSup_restrict_erase (s : Footprint) (p : Point α) :
    pointSup (s.restrict p) (s.erase p) = p := by
  funext i; ext x; by_cases h : i ∈ s <;> simp [restrict, erase, h]

/-- Restricting a point to a scope that contains its support changes nothing. -/
theorem restrict_eq_self_iff : s.restrict p = p ↔ ofSupport p ≤ s :=
  restrict_eq_self_iff'

@[simp] theorem restrict_ofSupport (p : Point α) : (ofSupport p).restrict p = p :=
  restrict_eq_self_iff.2 le_rfl

/-- Erasing a scope disjoint from the support changes nothing. -/
theorem erase_eq_self_iff : s.erase p = p ↔ Disjoint (ofSupport p) s :=
  erase_eq_self_iff'

/-! ## Overwrite and patch -/

theorem overwrite_apply_of_mem (h : i ∈ s) (q p : Point α) : s.overwrite q p i = q i := by
  ext x; simp [overwrite, h]

theorem overwrite_apply_of_not_mem (h : i ∉ s) (q p : Point α) : s.overwrite q p i = p i := by
  ext x; simp [overwrite, h]

/-- Overwriting copies holes: a cell inside the scope where the source is empty is
empty afterwards, whatever the target had there. -/
theorem overwrite_apply_hole (h : i ∈ s) (hq : q i = ∅) (p : Point α) :
    s.overwrite q p i = ∅ := by
  rw [overwrite_apply_of_mem h, hq]

theorem overwrite_eq_pointSup (s : Footprint) (q p : Point α) :
    s.overwrite q p = pointSup (s.restrict q) (s.erase p) := rfl

@[simp] theorem ofSupport_overwrite (s : Footprint) (q p : Point α) :
    ofSupport (s.overwrite q p) = s ⊓ ofSupport q ⊔ ofSupport p \ s := by
  rw [overwrite_eq_pointSup, ofSupport_pointSup, ofSupport_restrict, ofSupport_erase]

@[simp] theorem overwrite_bot (q p : Point α) : (⊥ : Footprint).overwrite q p = p := by
  funext i; exact overwrite_apply_of_not_mem not_mem_bot q p

@[simp] theorem overwrite_top (q p : Point α) : (⊤ : Footprint).overwrite q p = q := by
  funext i; exact overwrite_apply_of_mem mem_top q p

@[simp] theorem overwrite_self (s : Footprint) (p : Point α) : s.overwrite p p = p := by
  rw [overwrite_eq_pointSup, pointSup_restrict_erase]

/-- A second overwrite of the same scope replaces the first. -/
@[simp] theorem overwrite_overwrite (s : Footprint) (r q p : Point α) :
    s.overwrite r (s.overwrite q p) = s.overwrite r p := by
  funext i; by_cases h : i ∈ s <;> simp [overwrite_apply_of_mem, overwrite_apply_of_not_mem, h]

theorem patch_apply_of_nonempty (h : (q i).Nonempty) (p : Point α) : patch q p i = q i :=
  overwrite_apply_of_mem h q p

/-- A hole of the patch preserves the target cell. -/
theorem patch_apply_of_eq_empty (h : q i = ∅) (p : Point α) : patch q p i = p i :=
  overwrite_apply_of_not_mem (not_mem_ofSupport.2 h) q p

@[simp] theorem ofSupport_patch (q p : Point α) : ofSupport (patch q p) = ofSupport q ⊔ ofSupport p :=
  ofSupport_patch' q p

@[simp] theorem patch_empty (p : Point α) : patch empty p = p := by
  simp [patch]

theorem le_patch_right_of_disjoint (h : Disjoint (ofSupport q) (ofSupport p)) :
    p ≤ patch q p :=
  le_patch_right_of_disjoint' h

/-- An overwrite is a patch of the restricted source onto the erased target: the
erasure makes the holes of the source visible. -/
theorem overwrite_eq_patch (s : Footprint) (q p : Point α) :
    s.overwrite q p = patch (s.restrict q) (s.erase p) :=
  overwrite_eq_patch' s q p

/-- When the source has no hole in the scope, overwrite and patch agree. -/
theorem overwrite_eq_patch_of_support (h : ofSupport q = s) (p : Point α) :
    s.overwrite q p = patch q p := by
  rw [← h]; rfl

/-! ## Agreement -/

theorem agreeOn_iff_restrict_eq : AgreeOn s p q ↔ s.restrict p = s.restrict q :=
  agreeOn_iff_restrict_eq'

theorem AgreeOn.refl (s : Footprint) (p : Point α) : AgreeOn s p p := fun _ _ => rfl

theorem AgreeOn.symm (h : AgreeOn s p q) : AgreeOn s q p := fun i hi => (h i hi).symm

theorem AgreeOn.trans (h₁ : AgreeOn s p q) (h₂ : AgreeOn s q r) : AgreeOn s p r :=
  fun i hi => (h₁ i hi).trans (h₂ i hi)

theorem AgreeOn.anti (h : AgreeOn s p q) (hts : t ≤ s) : AgreeOn t p q :=
  fun i hi => h i (hts hi)

@[simp] theorem agreeOn_bot (p q : Point α) : AgreeOn ⊥ p q := fun _ hi => absurd hi not_mem_bot

theorem agreeOn_sup_iff : AgreeOn (s ⊔ t) p q ↔ AgreeOn s p q ∧ AgreeOn t p q := by
  simp only [AgreeOn, mem_sup, or_imp, forall_and]

theorem agreeOn_top_iff : AgreeOn ⊤ p q ↔ p = q :=
  ⟨fun h => funext fun i => h i mem_top, fun h => h ▸ AgreeOn.refl ⊤ p⟩

theorem agreeOn_overwrite (s : Footprint) (q p : Point α) : AgreeOn s (s.overwrite q p) q :=
  fun _ hi => overwrite_apply_of_mem hi q p

theorem agreeOn_compl_overwrite (s : Footprint) (q p : Point α) :
    AgreeOn sᶜ (s.overwrite q p) p :=
  fun _ hi => overwrite_apply_of_not_mem hi q p

/-- Overwrites of a scope with sources that agree on the scope are equal. -/
theorem overwrite_congr (h : AgreeOn s q r) (p : Point α) : s.overwrite q p = s.overwrite r p := by
  funext i; by_cases hi : i ∈ s <;> simp [overwrite_apply_of_mem, overwrite_apply_of_not_mem, hi, h i]

/-! ## Determinism and finite support -/

theorem _root_.Silmaril.PossibleString.Deterministic.restrict (hp : Deterministic p)
    (s : Footprint) :
    Deterministic (s.restrict p) := fun i => (hp i).anti (restrict_le s p i)

theorem _root_.Silmaril.PossibleString.Deterministic.erase (hp : Deterministic p) (s : Footprint) :
    Deterministic (s.erase p) := fun i => (hp i).anti (erase_le s p i)

theorem _root_.Silmaril.PossibleString.Deterministic.overwrite (hq : Deterministic q)
    (hp : Deterministic p) (s : Footprint) :
    Deterministic (s.overwrite q p) := fun i => by
  by_cases h : i ∈ s
  · rw [overwrite_apply_of_mem h]; exact hq i
  · rw [overwrite_apply_of_not_mem h]; exact hp i

theorem _root_.Silmaril.PossibleString.Deterministic.patch (hq : Deterministic q) (hp : Deterministic p) :
    Deterministic (patch q p) := hq.overwrite hp _

theorem finiteSupport_restrict_of_finite (hs : s.Finite) (p : Point α) :
    FiniteSupport (s.restrict p) := by
  rw [← finite_ofSupport_iff, ofSupport_restrict]; exact hs.inf_left _

theorem _root_.Silmaril.PossibleString.FiniteSupport.restrict (hp : FiniteSupport p)
    (s : Footprint) :
    FiniteSupport (s.restrict p) := by
  rw [← finite_ofSupport_iff, ofSupport_restrict]; exact Finite.inf_right _ hp

theorem _root_.Silmaril.PossibleString.FiniteSupport.patch (hq : FiniteSupport q)
    (hp : FiniteSupport p) :
    FiniteSupport (patch q p) := by
  rw [← finite_ofSupport_iff, ofSupport_patch]; exact Finite.sup hq hp

end Silmaril.PossibleString.Footprint
