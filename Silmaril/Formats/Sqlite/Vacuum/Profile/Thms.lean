module

public import Silmaril.Formats.Sqlite.Vacuum.Profile.Defs

/-! # Refinement laws for VACUUM support profiles -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

namespace Profile

variable {p q r : Profile} {requirements : Requirements}

/-- Refinement is reflexive. -/
theorem refines_refl (p : Profile) : p.Refines p := by
  intro feature h
  exact h

/-- Refinement is transitive. -/
theorem refines_trans (hpq : p.Refines q) (hqr : q.Refines r) : p.Refines r := by
  intro feature h
  exact hqr feature (hpq feature h)

/-- `bottom` refines every profile. -/
theorem bottom_refines (p : Profile) : bottom.Refines p := by
  intro feature h
  cases h

/-- Every profile refines `top`. -/
theorem refines_top (p : Profile) : p.Refines top := by
  intro feature h
  rfl

/-- The meet profile refines its left input. -/
theorem meet_refines_left (p q : Profile) : (meet p q).Refines p := by
  intro feature h
  simp [meet] at h
  exact h.1

/-- The meet profile refines its right input. -/
theorem meet_refines_right (p q : Profile) : (meet p q).Refines q := by
  intro feature h
  simp [meet] at h
  exact h.2

/-- A profile refines the join with any other profile. -/
theorem refines_join_left (p q : Profile) : p.Refines (join p q) := by
  intro feature h
  simp [join, h]

/-- A profile refines the join with any other profile. -/
theorem refines_join_right (p q : Profile) : q.Refines (join p q) := by
  intro feature h
  simp [join, h]

/-- Meet is the greatest lower bound with respect to `Refines`. -/
theorem refines_meet (hrp : r.Refines p) (hrq : r.Refines q) : r.Refines (meet p q) := by
  intro feature h
  simp [meet, hrp feature h, hrq feature h]

/-- Join is the least upper bound with respect to `Refines`. -/
theorem join_refines (hpr : p.Refines r) (hqr : q.Refines r) : (join p q).Refines r := by
  intro feature h
  simp [join] at h
  cases h with
  | inl hp => exact hpr feature hp
  | inr hq => exact hqr feature hq

/-- First monotonicity: widening a profile preserves admission. -/
theorem admits_mono (hpq : p.Refines q) (hp : p.Admits requirements) :
    q.Admits requirements := by
  intro feature hreq
  exact hpq feature (hp feature hreq)

end Profile

open Profile

variable {α invalid : Type} {p q : Profile} {requirements : Requirements} {value : α}

/-- A gate succeeds exactly when the profile admits the requirements. -/
theorem gate_eq_ok_of_admits (h : p.Admits requirements) :
    gate (invalid := invalid) p requirements value = .ok value := by
  simp [gate, h]

/-- A gate is unsupported when the profile does not admit the requirements. -/
theorem gate_eq_unsupported_of_not_admits (h : ¬ p.Admits requirements) :
    gate (invalid := invalid) p requirements value = .unsupported (.profile (missing p requirements)) := by
  simp [gate, h]

/-- Second monotonicity: widening a profile does not change the gated result on
inputs already admitted by the narrower profile. The rebuild value is therefore
independent of profile refinements for previously admitted bytes. -/
theorem gate_widen_eq (hpq : p.Refines q) (hp : p.Admits requirements) :
    gate (invalid := invalid) q requirements value = gate (invalid := invalid) p requirements value := by
  simp [gate, hp, Profile.admits_mono hpq hp]

end Silmaril.Formats.Sqlite.Vacuum
