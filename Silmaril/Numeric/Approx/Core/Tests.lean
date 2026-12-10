module

import Silmaril.Numeric.Approx.Core.Thms

open Silmaril.Numeric Silmaril.Numeric.Approx

-- The lifts are one-way. The NaN wrapper has endpoint constants but no order.
example : True := by
  fail_if_success have : RealView EReal := inferInstance
  fail_if_success have : ExtendedView Value := inferInstance
  fail_if_success have : LinearOrder Value := inferInstance
  fail_if_success have : GeneralView (Set Value) := inferInstance
  fail_if_success have : ExactView ℚ Exact.Decimal := inferInstance
  trivial

example (x : ℝ) : toValue x = Value.finite x := rfl
example (x : ℚ) : IsFinite x := isFinite x
example (x : Exact.Decimal) : ¬ IsNaN x := not_isNaN x
example (x : EReal) : ¬ IsNaN x := not_isNaN x
example (x : Dyadic) : OrderedEq x (Exact.Dyadic.toDecimal x) :=
  (orderedEq_real _ _).mpr rfl

-- The optional exact maps preserve the entire observation.
example (x : General Dyadic) : toValue (toGeneralExact x : General Exact.Decimal) = toValue x :=
  GeneralExactView.coherent (κ := Exact.Decimal) x
example (x : Extended Exact.Decimal) :
    toExtended (toExtendedExact x : Extended ℚ) = toExtended x :=
  ExtendedExactView.coherent (κ := ℚ) x
example (x : Dyadic) : (toGeneralExact x : General ℚ) = .num (Extended.finite x.toRat) := rfl
example : (toGeneralExact (⊥ : Extended Dyadic) : General ℚ) = ⊥ := rfl
example : (toGeneralExact (⊤ : General Exact.Decimal) : General ℚ) = ⊤ := rfl
example : (toGeneralExact (nan : General Dyadic) : General Exact.Decimal) = nan := rfl

example : ¬ IsFinite (⊤ : Extended ℚ) := fun h => (isFinite_iff _).mp h |>.2.2 rfl
example : ¬ IsFinite (⊥ : General Dyadic) := fun h => (isFinite_iff _).mp h |>.2.1 rfl
example : ¬ IsFinite (nan : Value) := fun h => (isFinite_iff _).mp h |>.1 rfl
example (x : ℝ) : OrderedLT (⊥ : Extended ℚ) x := EReal.bot_lt_coe x
example (x : ℝ) : OrderedLT x (⊤ : General Dyadic) := EReal.coe_lt_top x
example : ¬ OrderedEq (nan : Value) (nan : Value) := id
example (v : Value) : ¬ OrderedLT (nan : Value) v := Value.ordered_nan_left _ _
example (v : Value) : ¬ OrderedLE v (nan : Value) := Value.ordered_nan_right _ _

-- Representability includes specials. Its finite part need not fill an interval.
example : Representable (General ℚ) .nan := ⟨nan, rfl⟩
example : ¬ Representable EReal .nan := by
  rintro ⟨x, hx⟩
  exact not_isNaN x hx

example (v : Value) : point v (isPoint v) = v := by simp
example : ¬ IsPoint (∅ : Set Value) := by
  rintro ⟨v, h⟩
  have : v ∈ enclose (∅ : Set Value) := h.symm ▸ Set.mem_singleton v
  exact this

example : ¬ IsPoint ({.nan, Value.posInf} : Set Value) := by
  rintro ⟨v, h⟩
  change ({.nan, Value.posInf} : Set Value) = {v} at h
  have hn : WithNaN.nan = v := Set.mem_singleton_iff.mp (h ▸ Set.mem_insert _ _)
  have hi : Value.posInf = v := Set.mem_singleton_iff.mp (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
  cases hn.trans hi.symm
