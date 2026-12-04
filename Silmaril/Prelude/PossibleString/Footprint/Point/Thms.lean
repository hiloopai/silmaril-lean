module

public import Silmaril.Prelude.PossibleString.Footprint.Point.Defs
public import Silmaril.Prelude.Footprint.Thms
public import Silmaril.Prelude.PossibleString.Agreement.Thms
import Silmaril.Proofs.Prelude.PossibleString.FootprintPoint

/-!
# Footprints of set-valued points: theorems

* Support: `ofSupport` is monotone, sends `empty` to `⊥`, `singleton i x` to
  `single i` and `pointSup` to `⊔`; it is finite exactly when the point has finite
  support. Inside a scope it is the canonical `ActualSupportOn` (`cells_inf_ofSupport`).
* Restriction (the generic `restrict` of `PossibleString.Agreement` on `s.cells`) and
  erasure: the cell laws, including holes (`restrict_apply_hole`), the supports
  (`ofSupport_restrict`, `ofSupport_erase`), composition of scopes, and the split of a
  point into its part inside and outside a scope (`pointSup_restrict_erase`).
  Restricting to the actual support changes nothing (`restrict_ofSupport`).
* Overwrite and patch: the cell laws, supports (`ofSupport_overwrite`, `ofSupport_patch`),
  and the difference at holes: overwrite copies a hole of the source inside the scope
  (`overwrite_apply_hole`), patch keeps the target there (`patch_apply_hole`). An
  overwrite is a patch of the restricted source onto the erased target
  (`overwrite_eq_patch`).
* Agreement (`AgreeOn s.cells`, from `PossibleString.Agreement`): an overwrite agrees
  with its source inside the scope and with its target outside, and only the source's
  cells inside the scope matter (`overwrite_congr`).
* Determinism is preserved by every operation.
-/

public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.Footprint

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

/-- The actual support of a point inside a scope is the canonical `ActualSupportOn`. -/
theorem cells_inf_ofSupport (s : Footprint) (p : Point α) :
    (s ⊓ ofSupport p).cells = ActualSupportOn s.cells p := rfl

theorem finite_ofSupport_iff : (ofSupport p).Finite ↔ FiniteSupport p := Iff.rfl

/-! ## Restrict and erase -/

theorem restrict_apply_of_mem (h : i ∈ s) (p : Point α) : restrict s.cells p i = p i := by
  simp [restrict, show i ∈ s.cells from h]

theorem restrict_apply_of_not_mem (h : i ∉ s) (p : Point α) : restrict s.cells p i = ∅ := by
  simp [restrict, show i ∉ s.cells from h]

/-- A hole stays a hole under restriction. -/
theorem restrict_apply_hole (h : p i = ∅) (s : Footprint) : restrict s.cells p i = ∅ := by
  by_cases hi : i ∈ s
  · rw [restrict_apply_of_mem hi, h]
  · exact restrict_apply_of_not_mem hi p

theorem erase_apply_of_mem (h : i ∈ s) (p : Point α) : Silmaril.PossibleString.Footprint.erase s p i = ∅ :=
  restrict_apply_of_not_mem (s := sᶜ) (not_not.2 h) p

theorem erase_apply_of_not_mem (h : i ∉ s) (p : Point α) : Silmaril.PossibleString.Footprint.erase s p i = p i :=
  restrict_apply_of_mem (s := sᶜ) h p

theorem erase_eq_restrict_compl (s : Footprint) (p : Point α) : Silmaril.PossibleString.Footprint.erase s p = restrict sᶜ.cells p :=
  rfl

@[simp] theorem ofSupport_restrict (s : Footprint) (p : Point α) :
    ofSupport (restrict s.cells p) = s ⊓ ofSupport p := by
  ext i; by_cases h : i ∈ s <;> simp [restrict_apply_of_mem, restrict_apply_of_not_mem, h]

@[simp] theorem ofSupport_erase (s : Footprint) (p : Point α) :
    ofSupport (Silmaril.PossibleString.Footprint.erase s p) = ofSupport p \ s := by
  ext i; by_cases h : i ∈ s <;> simp [erase_apply_of_mem, erase_apply_of_not_mem, h]

theorem restrict_le (s : Footprint) (p : Point α) : restrict s.cells p ≤ p := fun i => by
  by_cases h : i ∈ s
  · rw [restrict_apply_of_mem h]
  · rw [restrict_apply_of_not_mem h]; exact Set.empty_subset _

theorem erase_le (s : Footprint) (p : Point α) : Silmaril.PossibleString.Footprint.erase s p ≤ p := restrict_le sᶜ p

theorem restrict_mono (hst : s ≤ t) (hpq : p ≤ q) : restrict s.cells p ≤ restrict t.cells q :=
  restrict_mono' hst hpq

theorem restrict_restrict (s t : Footprint) (p : Point α) :
    restrict s.cells (restrict t.cells p) = restrict (s ⊓ t).cells p :=
  restrict_restrict' s t p

theorem erase_erase (s t : Footprint) (p : Point α) : Silmaril.PossibleString.Footprint.erase s (Silmaril.PossibleString.Footprint.erase t p) = Silmaril.PossibleString.Footprint.erase (s ⊔ t) p := by
  funext i; by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [erase_apply_of_mem, erase_apply_of_not_mem, hs, ht]

@[simp] theorem restrict_top (p : Point α) : restrict (⊤ : Footprint).cells p = p :=
  funext fun _ => restrict_apply_of_mem mem_top p

@[simp] theorem restrict_bot (p : Point α) : restrict (⊥ : Footprint).cells p = empty :=
  funext fun _ => restrict_apply_of_not_mem not_mem_bot p

@[simp] theorem erase_bot (p : Point α) : Silmaril.PossibleString.Footprint.erase (⊥ : Footprint) p = p :=
  funext fun _ => erase_apply_of_not_mem not_mem_bot p

@[simp] theorem erase_top (p : Point α) : Silmaril.PossibleString.Footprint.erase (⊤ : Footprint) p = empty :=
  funext fun _ => erase_apply_of_mem mem_top p

/-- A point is the join of its part inside a scope and its part outside. -/
theorem pointSup_restrict_erase (s : Footprint) (p : Point α) :
    pointSup (restrict s.cells p) (Silmaril.PossibleString.Footprint.erase s p) = p := by
  funext i; by_cases h : i ∈ s <;>
    simp [restrict_apply_of_mem, restrict_apply_of_not_mem, erase_apply_of_mem,
      erase_apply_of_not_mem, h]

/-- Restricting a point to a scope that contains its support changes nothing. -/
theorem restrict_eq_self_iff : restrict s.cells p = p ↔ ofSupport p ≤ s :=
  restrict_eq_self_iff'

@[simp] theorem restrict_ofSupport (p : Point α) : restrict (ofSupport p).cells p = p :=
  restrict_eq_self_iff.2 le_rfl

/-- Erasing a scope disjoint from the support changes nothing. -/
theorem erase_eq_self_iff : Silmaril.PossibleString.Footprint.erase s p = p ↔ Disjoint (ofSupport p) s :=
  erase_eq_self_iff'

/-! ## Overwrite and patch -/

theorem overwrite_apply_of_mem (h : i ∈ s) (q p : Point α) : Silmaril.PossibleString.Footprint.overwrite s q p i = q i := by
  simp [overwrite, restrict_apply_of_mem h, erase_apply_of_mem h]

theorem overwrite_apply_of_not_mem (h : i ∉ s) (q p : Point α) : Silmaril.PossibleString.Footprint.overwrite s q p i = p i := by
  simp [overwrite, restrict_apply_of_not_mem h, erase_apply_of_not_mem h]

/-- Overwriting copies holes: a cell inside the scope where the source is empty is
empty afterwards, whatever the target had there. -/
theorem overwrite_apply_hole (h : i ∈ s) (hq : q i = ∅) (p : Point α) :
    Silmaril.PossibleString.Footprint.overwrite s q p i = ∅ := by
  rw [overwrite_apply_of_mem h, hq]

theorem overwrite_eq_pointSup (s : Footprint) (q p : Point α) :
    Silmaril.PossibleString.Footprint.overwrite s q p = pointSup (restrict s.cells q) (Silmaril.PossibleString.Footprint.erase s p) := rfl

@[simp] theorem ofSupport_overwrite (s : Footprint) (q p : Point α) :
    ofSupport (Silmaril.PossibleString.Footprint.overwrite s q p) = s ⊓ ofSupport q ⊔ ofSupport p \ s := by
  rw [overwrite_eq_pointSup, ofSupport_pointSup, ofSupport_restrict, ofSupport_erase]

@[simp] theorem overwrite_bot (q p : Point α) : Silmaril.PossibleString.Footprint.overwrite (⊥ : Footprint) q p = p :=
  funext fun _ => overwrite_apply_of_not_mem not_mem_bot q p

@[simp] theorem overwrite_top (q p : Point α) : Silmaril.PossibleString.Footprint.overwrite (⊤ : Footprint) q p = q :=
  funext fun _ => overwrite_apply_of_mem mem_top q p

@[simp] theorem overwrite_self (s : Footprint) (p : Point α) : Silmaril.PossibleString.Footprint.overwrite s p p = p := by
  rw [overwrite_eq_pointSup, pointSup_restrict_erase]

/-- A second overwrite of the same scope replaces the first. -/
@[simp] theorem overwrite_overwrite (s : Footprint) (r q p : Point α) :
    Silmaril.PossibleString.Footprint.overwrite s r (Silmaril.PossibleString.Footprint.overwrite s q p) = Silmaril.PossibleString.Footprint.overwrite s r p := by
  funext i; by_cases h : i ∈ s <;> simp [overwrite_apply_of_mem, overwrite_apply_of_not_mem, h]

theorem patch_apply_of_nonempty (h : (q i).Nonempty) (p : Point α) : patch q p i = q i :=
  overwrite_apply_of_mem h q p

/-- A hole of the patch preserves the target cell. -/
theorem patch_apply_hole (h : q i = ∅) (p : Point α) : patch q p i = p i :=
  overwrite_apply_of_not_mem (not_mem_ofSupport.2 h) q p

@[simp] theorem ofSupport_patch (q p : Point α) :
    ofSupport (patch q p) = ofSupport q ⊔ ofSupport p := by
  rw [patch, ofSupport_overwrite, inf_idem, sup_sdiff_self_right]

@[simp] theorem patch_empty (p : Point α) : patch empty p = p := by
  simp [patch]

theorem le_patch_right_of_disjoint (h : Disjoint (ofSupport q) (ofSupport p)) :
    p ≤ patch q p :=
  le_patch_right_of_disjoint' h

/-- An overwrite is a patch of the restricted source onto the erased target: the
erasure makes the holes of the source visible. -/
theorem overwrite_eq_patch (s : Footprint) (q p : Point α) :
    Silmaril.PossibleString.Footprint.overwrite s q p = patch (restrict s.cells q) (Silmaril.PossibleString.Footprint.erase s p) :=
  overwrite_eq_patch' s q p

/-- When the source has no hole in the scope, overwrite and patch agree. -/
theorem overwrite_eq_patch_of_support (h : ofSupport q = s) (p : Point α) :
    Silmaril.PossibleString.Footprint.overwrite s q p = patch q p := by
  rw [← h]; rfl

/-! ## Agreement -/

theorem agreeOn_overwrite (s : Footprint) (q p : Point α) : AgreeOn s.cells (Silmaril.PossibleString.Footprint.overwrite s q p) q :=
  fun _ hi => overwrite_apply_of_mem hi q p

theorem agreeOn_compl_overwrite (s : Footprint) (q p : Point α) :
    AgreeOn sᶜ.cells (Silmaril.PossibleString.Footprint.overwrite s q p) p :=
  fun _ hi => overwrite_apply_of_not_mem hi q p

/-- Overwrites of a scope with sources that agree on the scope are equal. -/
theorem overwrite_congr (h : AgreeOn s.cells q r) (p : Point α) :
    Silmaril.PossibleString.Footprint.overwrite s q p = Silmaril.PossibleString.Footprint.overwrite s r p := funext fun i => by
  by_cases hi : i ∈ s
  · rw [overwrite_apply_of_mem hi, overwrite_apply_of_mem hi, h i hi]
  · rw [overwrite_apply_of_not_mem hi, overwrite_apply_of_not_mem hi]

/-- Erasures of a scope agree when the points agree outside it. -/
theorem erase_congr (h : AgreeOn sᶜ.cells p q) : Silmaril.PossibleString.Footprint.erase s p = Silmaril.PossibleString.Footprint.erase s q :=
  agreeOn_restrict_iff.1 h

/-! ## Determinism and finite support -/

theorem _root_.Silmaril.PossibleString.Deterministic.restrict (hp : Deterministic p)
    (s : Footprint) :
    Deterministic (restrict s.cells p) := fun i => (hp i).anti (restrict_le s p i)

theorem _root_.Silmaril.PossibleString.Deterministic.erase (hp : Deterministic p) (s : Footprint) :
    Deterministic (Silmaril.PossibleString.Footprint.erase s p) := fun i => (hp i).anti (erase_le s p i)

theorem _root_.Silmaril.PossibleString.Deterministic.overwrite (hq : Deterministic q)
    (hp : Deterministic p) (s : Footprint) :
    Deterministic (Silmaril.PossibleString.Footprint.overwrite s q p) := fun i => by
  by_cases h : i ∈ s
  · rw [overwrite_apply_of_mem h]; exact hq i
  · rw [overwrite_apply_of_not_mem h]; exact hp i

theorem _root_.Silmaril.PossibleString.Deterministic.patch (hq : Deterministic q) (hp : Deterministic p) :
    Deterministic (patch q p) := hq.overwrite hp _

theorem finiteSupport_restrict_of_finite (hs : s.Finite) (p : Point α) :
    FiniteSupport (restrict s.cells p) := by
  rw [← finite_ofSupport_iff, ofSupport_restrict]; exact hs.inf_left _

theorem _root_.Silmaril.PossibleString.FiniteSupport.restrict (hp : FiniteSupport p)
    (s : Footprint) :
    FiniteSupport (restrict s.cells p) := by
  rw [← finite_ofSupport_iff, ofSupport_restrict]; exact Finite.inf_right _ hp

theorem _root_.Silmaril.PossibleString.FiniteSupport.patch (hq : FiniteSupport q)
    (hp : FiniteSupport p) :
    FiniteSupport (patch q p) := by
  rw [← finite_ofSupport_iff, ofSupport_patch]; exact Finite.sup hq hp

end Silmaril.PossibleString.Footprint
