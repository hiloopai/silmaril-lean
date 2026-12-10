module

public import Silmaril.Numeric.EFT.Product.Fused.Defs
public import Silmaril.Numeric.EFT.Product.Defs
import Silmaril.Numeric.EFT.Add.Thms
import Silmaril.Proofs.Numeric.EFT.Product.Fused.Lattice
import Silmaril.Proofs.Numeric.EFT.Product.Fused.Packed

/-! The exponent and FMA flag tests characterize exact reconstruction. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Product.Fused

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.EFT.Add
open Silmaril.Numeric.EFT.Product (Multiple)
open Silmaril.Numeric.EFT.Product.Fused

variable {F : Std.Interchange} {a b : Binary F} {x y h : ℚ}

private theorem checked?_of_finite (hh : value? (a * b) = some h) :
    checked? a b = if (Binary.fmaWith .nearestTiesToEven a b (-(a * b))).flags.inexact
      then none else some (twoProd a b) := by
  simp only [checked?, (finite_iff _).2 ⟨_, hh⟩, ↓reduceIte, twoProd, Binary.fma]

theorem checked?_iff (a b : Binary F) (z : Sum F) :
    checked? a b = some z ↔ z = twoProd a b ∧
      ∃ x y, value? a = some x ∧ value? b = some y ∧ z.Exact (x * y) := by
  constructor
  · intro hz
    have he : (a * b).fields.exp ≠ F.expMax := by
      intro he
      simp [checked?, he] at hz
    obtain ⟨h, hh⟩ := (finite_iff _).1 he
    obtain ⟨x, y, ha, hb⟩ := operands hh
    rw [checked?_of_finite hh] at hz
    split at hz
    · contradiction
    · rename_i hf
      cases Option.some.inj hz
      exact ⟨rfl, x, y, ha, hb, h, hh, mul_rounded ha hb hh, (flag_iff ha hb hh).1 (by simpa using hf)⟩
  · rintro ⟨rfl, x, y, ha, hb, h, hh, _, hl⟩
    change value? (a * b) = some h at hh
    rw [checked?_of_finite hh, (flag_iff ha hb hh).2 hl]
    rfl

theorem flags_empty_iff (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) :
    (Binary.fmaWith .nearestTiesToEven a b (-(a * b))).flags = {} ↔ Multiple F.fmt.qmin (x * y) := by
  constructor
  · intro hf
    have hl := (flag_iff ha hb hh).1 (by rw [hf])
    simpa using sum_multiple (value_spec hh).1 (value_spec hl).1
  · intro hm
    obtain ⟨hr, hu⟩ := product_residual (value_spec ha).1 (value_spec hb).1 (mul_rounded ha hb hh) hm
    exact flags_empty ha hb hh hr (hu.trans (value_spec hh).2)

theorem checked?_aligned_iff (ha : value? a = some x) (hb : value? b = some y) :
    (checked? a b).isSome = true ↔ (a * b).fields.exp ≠ F.expMax ∧ Multiple F.fmt.qmin (x * y) := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl, u, v, hu, hv, p, hp, _, hl⟩ := (checked?_iff _ _ _).1 hz
    rw [ha, Option.some.injEq] at hu
    rw [hb, Option.some.injEq] at hv
    subst u v
    exact ⟨(finite_iff _).2 ⟨_, hp⟩, by simpa using sum_multiple (value_spec hp).1 (value_spec hl).1⟩
  · rintro ⟨he, hm⟩
    obtain ⟨h, hh⟩ := (finite_iff _).1 he
    rw [checked?_of_finite hh, (flags_empty_iff ha hb hh).2 hm]
    rfl

/-- With finite high, rejection rules out every two-word representation of the product. -/
theorem checked?_possible_iff (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) :
    (checked? a b).isSome = true ↔
      ∃ c d : Binary F, ∃ u v, value? c = some u ∧ value? d = some v ∧ u + v = x * y := by
  rw [checked?_aligned_iff ha hb]
  constructor
  · rintro ⟨_, hm⟩
    have hf := (flags_empty_iff ha hb hh).2 hm
    have hl := (flag_iff ha hb hh).1 (by rw [hf])
    exact ⟨a * b, (twoProd a b).lo, h, x * y - h, hh, hl, by abel⟩
  · rintro ⟨_, _, _, _, hc, hd, he⟩
    exact ⟨(finite_iff _).2 ⟨_, hh⟩, he ▸ sum_multiple (value_spec hc).1 (value_spec hd).1⟩

end Silmaril.Proofs.Numeric.EFT.Product.Fused
