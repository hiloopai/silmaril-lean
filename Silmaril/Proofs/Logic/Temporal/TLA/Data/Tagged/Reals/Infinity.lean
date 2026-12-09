module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Infinity.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.InfinityProofs

universe u

open Value

theorem real_ne_infinity (r : ℝ) : real.{u} r ≠ infinity :=
  real_ne_tagged r (by decide) (by decide) _

theorem asReal_infinity : (infinity.{u}).asReal = none :=
  decode_eq_none fun ⟨r, h⟩ => real_ne_infinity r h

variable (policy : Unspecified.{u})

theorem extendedLe_eq_realLe {x y : Value.{u}} (hx : x = infinity → y.asReal = none)
    (hy : y = infinity → x.asReal = none) : extendedLe policy x y = realLe policy x y := by
  have c1 : ¬ (x = infinity ∧ y.asReal.isSome) := by
    rintro ⟨h, hs⟩
    simp [hx h] at hs
  have c2 : ¬ (x.asReal.isSome ∧ y = infinity) := by
    rintro ⟨hs, h⟩
    simp [hy h] at hs
  simp only [extendedLe, c1, c2, ite_false]

theorem extendedLe_bad {x y : Value.{u}} (hxy : x.asReal = none ∨ y.asReal = none) (hne : x ≠ y)
    (hx : x = infinity → y.asReal = none) (hy : y = infinity → x.asReal = none) :
    extendedLe policy x y = policy .le [x, y] := by
  rw [extendedLe_eq_realLe policy hx hy]
  rcases hxy with h | h
  · simp [realLe, h, hne]
  · cases hx' : x.asReal <;> simp [realLe, hx', h, hne]

theorem extendedLt_eq_realLt {x y : Value.{u}} (hx : x = infinity → y.asReal = none)
    (hy : y = infinity → x.asReal = none) : extendedLt policy x y = realLt policy x y := by
  rw [extendedLt, realLt, extendedLe_eq_realLe policy hx hy]

theorem extendedLe_self (x : Value.{u}) : extendedLe policy x x = boolean true := by
  have h : x = infinity → x.asReal = none := fun h => h ▸ asReal_infinity
  rw [extendedLe_eq_realLe policy h h, realLe_self]

theorem extendedLt_self (x : Value.{u}) : extendedLt policy x x = boolean false := by
  classical
  simp [extendedLt, ofProp]

theorem extendedLe_real (a b : ℝ) :
    extendedLe policy (real a) (real b) = ofProp (a ≤ b) := by
  rw [extendedLe_eq_realLe policy (fun h => absurd h (real_ne_infinity a))
    (fun h => absurd h (real_ne_infinity b)), realLe_real]

theorem extendedLt_real (a b : ℝ) :
    extendedLt policy (real a) (real b) = ofProp (a < b) := by
  rw [extendedLt_eq_realLt policy (fun h => absurd h (real_ne_infinity a))
    (fun h => absurd h (real_ne_infinity b)), realLt_real]

theorem extendedLe_real_infinity (a : ℝ) :
    extendedLe policy (real a) infinity = boolean true := by
  simp [extendedLe, real_ne_infinity]

theorem extendedLe_infinity_real (a : ℝ) :
    extendedLe policy infinity (real a) = boolean false := by
  simp [extendedLe]

theorem extendedLt_real_infinity (a : ℝ) :
    extendedLt policy (real a) infinity = boolean true := by
  classical
  simp [extendedLt, extendedLe_real_infinity, real_ne_infinity, ofProp]

theorem extendedLt_infinity_real (a : ℝ) :
    extendedLt policy infinity (real a) = boolean false := by
  classical
  simp [extendedLt, extendedLe_infinity_real, ofProp]

open ProtoReals in
theorem leArms_extendedLe {minf : Value.{u}} (hm : Infinities infinity minf)
    (below : policy .le [infinity, minf] = boolean false)
    (above : policy .le [minf, infinity] = boolean true) :
    LeArms (extendedLe policy) infinity minf where
  real := extendedLe_real policy
  infinity_le y hy := by
    rcases hy with hy | rfl
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hy
      rw [← asReal_eq_some.mp hb, extendedLe_infinity_real]
    · rw [extendedLe_bad policy (.inl asReal_infinity) hm.minus_ne.symm (fun _ => hm.minus_not_real)
        (fun h => absurd h hm.minus_ne), below]
  le_infinity x hx := by
    rcases hx with hx | rfl
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hx
      rw [← asReal_eq_some.mp ha, extendedLe_real_infinity]
    · rw [extendedLe_bad policy (.inl hm.minus_not_real) hm.minus_ne
        (fun h => absurd h hm.minus_ne) (fun _ => hm.minus_not_real), above]
  refl := extendedLe_self policy

open ProtoReals in
theorem LeArms.eq_extendedLe {le : Value.{u} → Value.{u} → Value.{u}} {minf : Value.{u}}
    (arms : LeArms le infinity minf) {x y : Value.{u}}
    (hx : x.asReal.isSome ∨ x = infinity) (hy : y.asReal.isSome ∨ y = infinity) :
    le x y = extendedLe policy x y := by
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hy
    rw [← asReal_eq_some.mp ha, ← asReal_eq_some.mp hb,
      arms.real, extendedLe_real]
  · rw [arms.le_infinity x (.inl hx)]
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hx
    rw [← asReal_eq_some.mp ha, extendedLe_real_infinity]
  · rw [arms.infinity_le y (.inl hy)]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hy
    rw [← asReal_eq_some.mp hb, extendedLe_infinity_real]
  · rw [arms.refl, extendedLe_self]

end Silmaril.Logic.Temporal.TLA.Data.Tagged.InfinityProofs
