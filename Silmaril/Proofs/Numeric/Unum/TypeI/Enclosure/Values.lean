module

public import Silmaril.Numeric.Unum.TypeI.Enclosure.Defs
public import Mathlib.Basic.Finite.Defs
import Silmaril.Numeric.Unum.TypeI.Thms
import Silmaril.Numeric.Approx.Core.Thms
import Mathlib.Order.Interval.Set.Infinite

/-! A genuine open interval cannot satisfy the singleton extraction contract. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeI.Enclosure

open Silmaril.Numeric.Unum.TypeI Silmaril.Numeric.Approx

variable {E : Env}

theorem infinite (x : Word E) (h : x.kind = .gap ∨ x.kind = .ray) :
    (enclose x).Infinite := by
  have inj : Function.Injective Value.finite := fun _ _ => Value.finite_inj.mp
  have lt : x.near.toReal < x.far.toReal := Rat.cast_lt.mpr x.near_lt_far
  change x.observations.Infinite
  rcases h with h | h <;> simp only [Word.observations, h] <;>
    apply Set.Infinite.image inj.injOn
  · split
    · exact Set.Ioo_infinite (neg_lt_neg lt)
    · exact Set.Ioo_infinite lt
  · split
    · exact Set.Iio_infinite _
    · exact Set.Ioi_infinite _

theorem isPoint_iff (x : Word E) :
    IsPoint x ↔ x.kind = .point ∨ x.kind = .infinity ∨ x.kind = .nan := by
  constructor
  · rintro ⟨v, hv⟩
    have no : ¬ (x.kind = .gap ∨ x.kind = .ray) := by
      intro h
      exact infinite x h (hv ▸ Set.finite_singleton v)
    cases hk : x.kind <;> simp_all
  · change _ → ∃ v, x.observations = {v}
    rintro (h | h | h) <;> simp [Word.observations, h]

end Silmaril.Proofs.Numeric.Unum.TypeI.Enclosure
