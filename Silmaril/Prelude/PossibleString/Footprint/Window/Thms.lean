module

public import Silmaril.Prelude.PossibleString.Footprint.Window.Defs
public import Silmaril.Prelude.Footprint.Interval.Thms
public import Silmaril.Prelude.PossibleString.Footprint.Point.Thms
public import Silmaril.Prelude.PossibleString.Window.Thms
import Silmaril.Proofs.Prelude.PossibleString.FootprintWindow

/-!
# Footprints of windows: theorems

* The actual support of a window is inside its declared range (`ofWindow_le_declared`).
* Reading a contiguous window from a point clips the point's actual support to the
  declared range (`ofWindow_pointWindow`); clipping a window intersects its actual
  support with the scope and keeps its declared range (`ofWindow_clipWindow`,
  `declared_clipWindow`); reading from a restricted point is a clipped read
  (`pointWindow_restrict`).
* A window observed by a point has its actual support inside the point's
  (`Observes.ofWindow_le`), and observation by a restricted point is observation
  with the support inside the scope (`observes_restrict_iff`).
* Frame laws: a read depends only on the cells of its declared range
  (`pointWindow_congr`), so an overwrite disjoint from that range does not change the
  read, and an overwrite covering it reads the source.
* Strided windows: the actual support is the point's support on the sampled
  coordinates; a zero stride samples one coordinate.
-/

public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.Footprint Silmaril.Interval

open Silmaril.Proofs.Prelude.PossibleString.FootprintWindow

universe u

variable {α : Type u} {p q : Point α} {s : Footprint} {w : Window α} {i : Nat}

/-! ## Declared range and actual support -/

@[simp] theorem mem_declared : i ∈ declared w ↔ w.start ≤ i ∧ i < w.start + w.length := Iff.rfl

@[simp] theorem mem_ofWindow : i ∈ ofWindow w ↔ ∃ j, w.coord j = i ∧ (w.values j).Nonempty :=
  Iff.rfl

theorem ofWindow_le_declared (w : Window α) : ofWindow w ≤ declared w := by
  rintro _ ⟨j, rfl, -⟩; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩

@[simp] theorem finite_declared (w : Window α) : (declared w).Finite := finite_ofInterval _

theorem finite_ofWindow (w : Window α) : (ofWindow w).Finite :=
  (finite_declared w).anti (ofWindow_le_declared w)

@[simp] theorem declared_emptyWindow (start : Nat) : declared (emptyWindow (α := α) start) = ⊥ :=
  ofInterval_eq_bot_iff.2 (by simp [Interval.Nonempty, emptyWindow])

@[simp] theorem ofWindow_emptyWindow (start : Nat) : ofWindow (emptyWindow (α := α) start) = ⊥ :=
  le_bot_iff.1 (declared_emptyWindow (α := α) start ▸ ofWindow_le_declared _)

@[simp] theorem declared_singletonWindow (j : Nat) (x : α) : declared (singletonWindow j x) = single j := by
  rw [single_eq_ofInterval]; rfl

@[simp] theorem ofWindow_singletonWindow (j : Nat) (x : α) : ofWindow (singletonWindow j x) = single j :=
  ofWindow_singletonWindow' j x

@[simp] theorem declared_pointWindow (p : Point α) (start length : Nat) :
    declared (pointWindow p start length) = ofInterval ⟨start, start + length⟩ := rfl

/-- The actual support of a contiguous read is the point's support clipped to the
declared range. -/
theorem ofWindow_pointWindow (p : Point α) (start length : Nat) :
    ofWindow (pointWindow p start length) = ofSupport p ⊓ ofInterval ⟨start, start + length⟩ :=
  ofWindow_pointWindow' p start length

/-! ## Actual support of reads after scope operations

The read range clips the support laws of `Footprint.Point`: holes of the source inside
an overwritten scope are holes of the read, while a patch shows the target there. -/

theorem ofWindow_pointWindow_restrict (s : Footprint) (p : Point α) (start length : Nat) :
    ofWindow (pointWindow (restrict s.cells p) start length) =
      s ⊓ ofSupport p ⊓ ofInterval ⟨start, start + length⟩ := by
  rw [ofWindow_pointWindow, ofSupport_restrict]

theorem ofWindow_pointWindow_erase (s : Footprint) (p : Point α) (start length : Nat) :
    ofWindow (pointWindow (Silmaril.PossibleString.Footprint.erase s p) start length) =
      ofSupport p \ s ⊓ ofInterval ⟨start, start + length⟩ := by
  rw [ofWindow_pointWindow, ofSupport_erase]

theorem ofWindow_pointWindow_overwrite (s : Footprint) (q p : Point α) (start length : Nat) :
    ofWindow (pointWindow (Silmaril.PossibleString.Footprint.overwrite s q p) start length) =
      (s ⊓ ofSupport q ⊔ ofSupport p \ s) ⊓ ofInterval ⟨start, start + length⟩ := by
  rw [ofWindow_pointWindow, ofSupport_overwrite]

theorem ofWindow_pointWindow_patch (q p : Point α) (start length : Nat) :
    ofWindow (pointWindow (patch q p) start length) =
      (ofSupport q ⊔ ofSupport p) ⊓ ofInterval ⟨start, start + length⟩ := by
  rw [ofWindow_pointWindow, ofSupport_patch]

/-- An address of the read range where the overwrite's source has a hole is not in the
support of the read. -/
theorem not_mem_ofWindow_pointWindow_overwrite_hole {start length : Nat} (h : i ∈ s)
    (hq : q i = ∅) (p : Point α) : i ∉ ofWindow (pointWindow (Silmaril.PossibleString.Footprint.overwrite s q p) start length) := by
  rw [ofWindow_pointWindow, mem_inf, mem_ofSupport, overwrite_apply_hole h hq p]
  exact fun hi => Set.not_nonempty_empty hi.1

/-- An address of the read range where the patch has a hole is in the support of the read
exactly when the target has a value there. -/
theorem mem_ofWindow_pointWindow_patch_hole {start length : Nat} (hq : q i = ∅) (p : Point α) :
    i ∈ ofWindow (pointWindow (patch q p) start length) ↔
      i ∈ ofWindow (pointWindow p start length) := by
  rw [ofWindow_pointWindow, ofWindow_pointWindow, mem_inf, mem_inf, mem_ofSupport, mem_ofSupport,
    patch_apply_hole hq]

/-! ## Clipping -/

@[simp] theorem declared_clipWindow (s : Footprint) (w : Window α) :
    declared (clipWindow s w) = declared w := rfl

@[simp] theorem ofWindow_clipWindow (s : Footprint) (w : Window α) :
    ofWindow (clipWindow s w) = s ⊓ ofWindow w :=
  ofWindow_clipWindow' s w

theorem clipWindow_values (s : Footprint) (w : Window α) (j : Fin w.length) :
    (clipWindow s w).values j = {x | w.coord j ∈ s ∧ x ∈ w.values j} := rfl

@[simp] theorem clipWindow_top (w : Window α) : clipWindow ⊤ w = w := by
  cases w; simp [clipWindow, Window.coord]

/-- Reading a window from a restricted point is clipping the read. -/
theorem pointWindow_restrict (s : Footprint) (p : Point α) (start length : Nat) :
    pointWindow (restrict s.cells p) start length = clipWindow s (pointWindow p start length) :=
  pointWindow_restrict' s p start length

/-! ## Observation -/

theorem Observes.ofWindow_le (h : Observes p w) : ofWindow w ≤ ofSupport p := by
  rintro _ ⟨j, rfl, hj⟩; exact hj.mono (h j)

theorem Observes.clipWindow (h : Observes p w) (s : Footprint) :
    Observes (restrict s.cells p) (clipWindow s w) := fun j _ hx =>
  (restrict_apply_of_mem hx.1 p).symm ▸ h j hx.2

/-- A restricted point observes a window exactly when the unrestricted point does
and the window's actual support is inside the scope. -/
theorem observes_restrict_iff : Observes (restrict s.cells p) w ↔ Observes p w ∧ ofWindow w ≤ s :=
  observes_restrict_iff'

/-! ## Frame laws -/

/-- A contiguous read depends only on the cells of its declared range. -/
theorem pointWindow_congr {start length : Nat} (h : AgreeOn (ofInterval ⟨start, start + length⟩).cells p q) :
    pointWindow p start length = pointWindow q start length :=
  pointWindow_congr' h

/-- An overwrite disjoint from the declared range does not change a read. -/
theorem pointWindow_overwrite_of_disjoint {start length : Nat}
    (h : Disjoint s (ofInterval ⟨start, start + length⟩)) (q p : Point α) :
    pointWindow (Silmaril.PossibleString.Footprint.overwrite s q p) start length = pointWindow p start length :=
  pointWindow_congr fun _ hi =>
    overwrite_apply_of_not_mem (fun hs => disjoint_iff_forall_mem.1 h _ hs hi) q p

/-- An overwrite covering the declared range reads its source, holes included. -/
theorem pointWindow_overwrite_of_le {start length : Nat}
    (h : ofInterval ⟨start, start + length⟩ ≤ s) (q p : Point α) :
    pointWindow (Silmaril.PossibleString.Footprint.overwrite s q p) start length = pointWindow q start length :=
  pointWindow_congr fun _ hi => overwrite_apply_of_mem (h hi) q p

/-! ## Strided windows -/

@[simp] theorem mem_declaredStrided {w : StridedWindow α} :
    i ∈ declaredStrided w ↔ ∃ j, w.sourceCoord j = i := Iff.rfl

@[simp] theorem mem_ofStridedWindow {w : StridedWindow α} :
    i ∈ ofStridedWindow w ↔ ∃ j, w.sourceCoord j = i ∧ (w.values j).Nonempty := Iff.rfl

theorem ofStridedWindow_le_declaredStrided (w : StridedWindow α) :
    ofStridedWindow w ≤ declaredStrided w := fun _ ⟨j, hj, _⟩ => ⟨j, hj⟩

/-- The actual support of a strided read is the point's support on the sampled
coordinates. -/
theorem ofStridedWindow_strideWindow (p : Point α) (start stride length : Nat) :
    ofStridedWindow (strideWindow p start stride length) =
      ofSupport p ⊓ declaredStrided (strideWindow p start stride length) :=
  ofStridedWindow_strideWindow' p start stride length

/-- A nonempty strided window with zero stride samples only its start. -/
theorem declaredStrided_strideWindow_zero (p : Point α) (start length : Nat) (h : 0 < length) :
    declaredStrided (strideWindow p start 0 length) = single start :=
  declaredStrided_strideWindow_zero' p start length h

/-- A stride of one reads the same cells as a contiguous window. -/
theorem ofStridedWindow_strideWindow_one (p : Point α) (start length : Nat) :
    ofStridedWindow (strideWindow p start 1 length) = ofWindow (pointWindow p start length) := by
  ext i; simp [StridedWindow.sourceCoord, strideWindow, pointWindow, Window.coord]

end Silmaril.PossibleString.Footprint
