module

public import Silmaril.Numeric.Unum.TypeI.Defs
import Silmaril.Proofs.Numeric.Unum.TypeI.Codec
import Silmaril.Proofs.Numeric.Unum.TypeI.Lattice

/-! # Word round trips and distances on a fixed-width Type I lattice -/

public section

namespace Silmaril.Numeric.Unum.TypeI.Word

variable {E : Env}

theorem pack_lt (x : Word E) : x.pack < 2 ^ x.width :=
  Proofs.Numeric.Unum.TypeI.pack_lt x

@[simp] theorem unpack_pack (x : Word E) : unpack? E x.pack = some x :=
  Proofs.Numeric.Unum.TypeI.unpack_pack x

theorem unpack_eq_some_iff (n : Nat) (x : Word E) : unpack? E n = some x ↔ x.pack = n :=
  ⟨Proofs.Numeric.Unum.TypeI.pack_unpack, fun h => h ▸ unpack_pack x⟩

/-- The step is measured at the word's own widths. -/
theorem far_eq (x : Word E) : x.far.toRat = x.near.toRat + 2 ^ scale x.w x.t x.exp :=
  Proofs.Numeric.Unum.TypeI.far_eq x

theorem near_lt_far (x : Word E) : x.near.toRat < x.far.toRat := by
  rw [far_eq]
  exact lt_add_of_pos_right _ (zpow_pos (by decide) _)

/-- Incrementing past the last fraction carries into the exponent. -/
theorem carry (w t e : Nat) : magnitude w t e (2 ^ t) = magnitude w t (e + 1) 0 :=
  Proofs.Numeric.Unum.TypeI.carry w t e

/-- Every bounded gap ends at the next exact magnitude with the same sign and widths. -/
theorem gap_successor (x : Word E) (h : x.kind = .gap) :
    ∃ y : Word E, y.w = x.w ∧ y.t = x.t ∧ y.sign = x.sign ∧
      y.exp * 2 ^ y.t + y.frac = x.exp * 2 ^ x.t + x.frac + 1 ∧
      y.kind = .point ∧ y.near = x.far :=
  Proofs.Numeric.Unum.TypeI.gap_successor x h

end Silmaril.Numeric.Unum.TypeI.Word
