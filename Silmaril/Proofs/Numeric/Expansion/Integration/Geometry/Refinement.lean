module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Expansion
import Silmaril.Proofs.Numeric.Expansion.Integration.Geometry.Plan
import Silmaril.Numeric.Expansion.Thms

/-! # Exactness and normality through partial expansion operations -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Geometry

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Geometry

variable {F : Std.Interchange} {α : Type} {t : Backend F α} {b : Bands α}

private def Represents (t : Backend F α) (b : Bands α) (x : Option (List α)) (v : ℚ) : Prop :=
  ∀ xs, x = some xs → Normal t.ops b xs ∧ value t.ops xs = v

private theorem preserves (h : t.Lawful b) :
    t.arithmetic.Preserves (Arithmetic.scalar ℚ) (fun _ => Represents t b) := by
  constructor
  · intro i x y X Y hx hy zs he
    simp only [Backend.arithmetic, bind, Option.bind_eq_some_iff] at he
    obtain ⟨xs, hxs, ys, hys, hz⟩ := he
    exact ⟨sum_normal h.separated (hx xs hxs).1 hz,
      (sum_value h.sum hz).trans (congrArg₂ (· + ·) (hx xs hxs).2 (hy ys hys).2)⟩
  · intro i x y X Y hx hy zs he
    simp only [Backend.arithmetic, bind, Option.bind_eq_some_iff] at he
    obtain ⟨xs, hxs, ys, hys, hz⟩ := he
    refine ⟨sum_normal h.separated (hx xs hxs).1 hz, ?_⟩
    rw [sum_value h.sum hz, map_neg_value t.neg h.neg, (hx xs hxs).2, (hy ys hys).2]
    exact (sub_eq_add_neg _ _).symm
  · intro i j x y X Y hx hy zs he
    simp only [Backend.arithmetic, bind, Option.bind_eq_some_iff] at he
    obtain ⟨xs, hxs, ys, hys, hz⟩ := he
    exact ⟨product_normal h.separated hz,
      (product_value h.sum h.product hz).trans (congrArg₂ (· * ·) (hx xs hxs).2 (hy ys hys).2)⟩

private def sizes : Arithmetic ℕ := ⟨(· + ·), (· + ·), (· * ·)⟩

-- Doubling lengths absorbs the factor of two in the expansion product bound.
private def Short (x : Option (List α)) (n : ℕ) : Prop :=
  ∀ xs, x = some xs → 2 * xs.length ≤ n

private theorem sizes_preserved (t : Backend F α) :
    t.arithmetic.Preserves sizes (fun _ => Short) := by
  constructor
  · intro i x y X Y hx hy zs he
    simp only [Backend.arithmetic, bind, Option.bind_eq_some_iff] at he
    obtain ⟨xs, hxs, ys, hys, hz⟩ := he
    have := sum_length hz
    have := hx xs hxs
    have := hy ys hys
    change 2 * zs.length ≤ X + Y
    omega
  · intro i x y X Y hx hy zs he
    simp only [Backend.arithmetic, bind, Option.bind_eq_some_iff] at he
    obtain ⟨xs, hxs, ys, hys, hz⟩ := he
    have hh := sum_length hz
    rw [List.length_map] at hh
    have := hx xs hxs
    have := hy ys hys
    change 2 * zs.length ≤ X + Y
    omega
  · intro i j x y X Y hx hy zs he
    simp only [Backend.arithmetic, bind, Option.bind_eq_some_iff] at he
    obtain ⟨xs, hxs, ys, hys, hz⟩ := he
    calc
      2 * zs.length ≤ 2 * (2 * xs.length * ys.length) := Nat.mul_le_mul_left _ (product_length hz)
      _ = (2 * xs.length) * (2 * ys.length) := by ac_rfl
      _ ≤ X * Y := Nat.mul_le_mul (hx xs hxs) (hy ys hys)

theorem expansion_length (q : Packed F) {xs : List α} (he : expansion? t q = some xs) :
    2 * xs.length ≤ q.terms * 4 ^ q.degree := by
  have hb : sizes.eval (q.map fun _ => 2) = q.terms * 4 ^ q.degree := by
    cases q <;> simp only [Query.degree, Query.terms, Query.map, Point2.map, Point3.map] <;>
      decide +kernel
  rw [← hb]
  apply eval_related (sizes_preserved t) q _ _ _ xs he
  intro x _ ys hy
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hy
  unfold emit
  split <;> simp

theorem expansion_spec (h : t.Lawful b) (q : Packed F) (hq : Finite q) {xs : List α}
    (he : expansion? t q = some xs) :
    Normal t.ops b xs ∧ value t.ops xs = determinant q := by
  apply eval_related (preserves h) q _ Filter.value _ xs he
  intro x hx ys hy
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hy
  refine ⟨emit_normal _ _ _, ?_⟩
  rw [emit_value, value, add_zero, h.encode x a (hq x hx) ha]

theorem refine_sound (h : t.Lawful b) (q : Packed F) (hq : Finite q) {s : Ordering}
    (hs : refine? t q = some s) : s = sign (determinant q) := by
  obtain ⟨xs, he, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hn, hv⟩ := expansion_spec h q hq he
  have hl := leading_sign h.fits h.zero hn
  simp only [← hv, sign, hl.1, hl.2.1]

end Silmaril.Proofs.Numeric.Expansion.Geometry
