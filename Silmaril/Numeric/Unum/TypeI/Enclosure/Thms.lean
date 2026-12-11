module

public import Silmaril.Numeric.Unum.TypeI.Enclosure.Defs
public import Mathlib.Basic.Finite.Defs
import Silmaril.Proofs.Numeric.Unum.TypeI.Enclosure.Values

/-! # Which words denote singletons? -/

public section

namespace Silmaril.Numeric.Unum.TypeI.Word

open Approx

variable {E : Env} (x : Word E)

theorem enclose_point (h : x.kind = .point) :
    enclose x = {toValue (if x.sign then -x.near.toRat else x.near.toRat)} := by
  change x.observations = _
  simp only [observations, h]

theorem enclose_infinity (h : x.kind = .infinity) :
    enclose x = {if x.sign then Value.negInf else Value.posInf} := by
  change x.observations = _
  simp only [observations, h]

theorem enclose_nan (h : x.kind = .nan) : enclose x = {.nan} := by
  change x.observations = _
  simp only [observations, h]

theorem enclose_gap (h : x.kind = .gap) :
    enclose x = Value.finite '' (if x.sign then Set.Ioo (-x.far.toReal) (-x.near.toReal)
                                          else Set.Ioo x.near.toReal x.far.toReal) := by
  change x.observations = _
  simp only [observations, h]

theorem enclose_ray (h : x.kind = .ray) :
    enclose x = Value.finite '' (if x.sign then Set.Iio (-x.near.toReal)
                                          else Set.Ioi x.near.toReal) := by
  change x.observations = _
  simp only [observations, h]

theorem enclose_infinite (h : x.kind = .gap ∨ x.kind = .ray) :
    (enclose x).Infinite :=
  Proofs.Numeric.Unum.TypeI.Enclosure.infinite x h

/-- NaN is a singleton unordered observation. No gap or ray admits point extraction. -/
theorem isPoint_iff : IsPoint x ↔ x.kind = .point ∨ x.kind = .infinity ∨ x.kind = .nan :=
  Proofs.Numeric.Unum.TypeI.Enclosure.isPoint_iff x

end Silmaril.Numeric.Unum.TypeI.Word
