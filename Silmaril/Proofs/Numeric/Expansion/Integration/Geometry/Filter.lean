module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Defs
import Silmaril.Proofs.Numeric.Expansion.Integration.Geometry.Plan
import Silmaril.Numeric.Expansion.Filter.Thms
import Mathlib.Tactic.Linarith

/-! # Integer enclosures, common scale and exact fallback -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Geometry

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Geometry

private theorem product_error (x y a b r s : ℚ) (hx : |x - a| ≤ r) (hy : |y - b| ≤ s) :
    |x * y - a * b| ≤ |a| * s + r * |b| + r * s := by
  rw [show x * y - a * b = a * (y - b) + (x - a) * b + (x - a) * (y - b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem balls_preserve : balls.Preserves (Arithmetic.scalar ℚ) (fun _ => Contains) := by
  constructor
  · intro i a b x y hx hy
    simp only [Contains, balls, Arithmetic.scalar, Int.cast_add, abs_le] at *
    constructor <;> linarith
  · intro i a b x y hx hy
    simp only [Contains, balls, Arithmetic.scalar, Int.cast_add, Int.cast_sub, abs_le] at *
    constructor <;> linarith
  · intro i j a b x y hx hy
    simpa only [Contains, balls, Arithmetic.scalar, Int.cast_add, Int.cast_mul, Int.cast_abs]
      using product_error x y a.center b.center a.radius b.radius hx hy

variable {F : Std.Interchange}

private theorem shift_le (q : Packed F) (x : Binary F) (hx : x ∈ q.coords) :
    Filter.shift x + (F.t + 1 - 29) ≤ commonShift q := by
  have aux (l : List ℕ) (k : ℕ) (hk : k ∈ l) : k ≤ l.foldr max 0 := by
    induction l with
    | nil => simp at hk
    | cons a l ih =>
      rcases List.mem_cons.mp hk with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  exact Nat.add_le_add_right (aux _ _ (List.mem_map.mpr ⟨x, hx, rfl⟩)) _

theorem enclosure (q : Packed F) (hq : Finite q) :
    Contains (estimate q) (determinant q * (2 / Filter.step F (commonShift q)) ^ q.degree) := by
  let d := commonShift q
  let g := fun x : Binary F => Filter.value x * (2 / Filter.step F d)
  have eqn := scaled q g Filter.value (2 / Filter.step F d) (fun _ _ => rfl)
  unfold determinant
  rw [← eqn]
  apply eval_related balls_preserve q
  intro x hx
  have hd := shift_le q x hx
  have h := abs_le.mp (Filter.rounded_error x (hq x hx) (d := d) (by unfold d; omega))
  simp only [Contains, g, Int.cast_mul, Int.cast_ofNat, Int.cast_one, abs_le]
  rw [show Filter.value x * (2 / Filter.step F d) = 2 * (Filter.value x / Filter.step F d) by ring]
  constructor <;> linarith

private def majorant : Arithmetic ℤ := ⟨(· + ·), (· + ·), (· * ·)⟩

private theorem bounds : balls.Preserves majorant
    (fun _ a m => 0 ≤ a.radius ∧ |a.center| + a.radius ≤ m) := by
  constructor
  · intro i a b x y ha hb
    dsimp [balls, majorant]
    constructor <;> linarith [abs_add_le a.center b.center]
  · intro i a b x y ha hb
    dsimp [balls, majorant]
    constructor <;> linarith [abs_sub a.center b.center]
  · intro i j a b x y ha hb
    dsimp [balls, majorant]
    have ar := ha.1
    have br := hb.1
    constructor
    · positivity
    · rw [abs_mul]
      calc
        _ = (|a.center| + a.radius) * (|b.center| + b.radius) := by ring
        _ ≤ x * y := mul_le_mul ha.2 hb.2 (by positivity)
          ((by positivity : 0 ≤ |a.center| + a.radius).trans ha.2)

private theorem majorant_eval {α : Type} (q : Query α) (c : ℤ) :
    majorant.eval (q.map fun _ => c) = q.terms * (2 * c) ^ q.degree := by
  cases q <;>
    simp only [Query.degree, Query.terms, Query.map, Point2.map, Point3.map, Arithmetic.eval,
      Arithmetic.delta2, Arithmetic.delta3, Arithmetic.triple, Arithmetic.cross,
      Arithmetic.lift3, Arithmetic.lift2, majorant, Nat.cast_ofNat] <;> ring

theorem gridDet_bound (q : Packed F) (hq : Finite q) :
    |gridDet q| ≤ q.terms * (2 * 2 ^ Filter.indexBits F) ^ q.degree := by
  have h : (Arithmetic.scalar ℤ).Preserves majorant (fun _ a m => |a| ≤ m) := by
    constructor
    · intro i a b x y ha hb
      exact (abs_add_le _ _).trans (add_le_add ha hb)
    · intro i a b x y ha hb
      exact (abs_sub _ _).trans (add_le_add ha hb)
    · intro i j a b x y ha hb
      change |a * b| ≤ x * y
      rw [abs_mul]
      exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [← majorant_eval]
  exact eval_related h q Filter.index _ (fun x hx => (Filter.index_bound x (hq x hx)).le)

theorem estimate_bound (q : Packed F) :
    0 ≤ (estimate q).radius ∧ |(estimate q).center| + (estimate q).radius < 2 ^ q.filterBits := by
  let m := fun _ : Binary F => (2 ^ 30 + 1 : ℤ)
  have h := eval_related bounds q (fun x => ⟨2 * Filter.rounded x (commonShift q), 1⟩) m (by
    intro x hx
    have hh := Filter.rounded_bound x (shift_le q x hx)
    dsimp [m]
    rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    constructor <;> omega)
  refine ⟨h.1, h.2.trans_lt ?_⟩
  rw [show m = (fun _ => (2 ^ 30 + 1 : ℤ)) from rfl, majorant_eval]
  cases q <;> simp only [Query.terms, Query.degree, Query.filterBits] <;> decide +kernel

theorem gridDet_exact (q : Packed F) (hq : Finite q) :
    determinant q = (gridDet q : ℚ) * Filter.step F 0 ^ q.degree := by
  unfold determinant gridDet
  rw [← cast_eval]
  exact scaled q _ _ _ (fun x hx => Filter.value_index x (hq x hx))

theorem sign_scale (x s : ℚ) (hs : 0 < s) : sign (x * s) = sign x := by
  simp [sign, mul_neg_iff, hs, not_lt.mpr hs.le]

private theorem ball_sound {a : Ball} {x : ℚ} (h : Contains a x) {s : Ordering}
    (hs : a.sign? = some s) : s = sign x := by
  have he := abs_le.mp h
  unfold Predicate.Estimate.sign? at hs
  split_ifs at hs with hl hu
  · have hlt : (a.center : ℚ) < -a.radius := by exact_mod_cast hl
    have hn : x < 0 := by linarith
    simpa [sign, hn] using hs.symm
  · have hgt : (a.radius : ℚ) < a.center := by exact_mod_cast hu
    have hp : 0 < x := by linarith
    simpa [sign, hp, not_lt.mpr hp.le] using hs.symm

theorem filter_sound (q : Packed F) (hq : Finite q) {s : Ordering}
    (hs : (estimate q).sign? = some s) : s = sign (determinant q) :=
  (ball_sound (enclosure q hq) hs).trans
    (sign_scale _ _ (pow_pos (div_pos (by norm_num) (Filter.step_pos F _)) _))

theorem decideWith_spec (refine : Packed F → Option Ordering) (q : Packed F)
    (hr : Finite q → ∀ s, refine q = some s → s = sign (determinant q)) :
    (decideWith refine q).map Predicate.Answer.sign =
      if Finite q then some (sign (determinant q)) else none := by
  unfold decideWith
  split_ifs with h
  · cases hs : (estimate q).sign? with
    | some s => exact congrArg some (filter_sound q h hs)
    | none =>
      cases ht : refine q with
      | some s => exact congrArg some (hr h s ht)
      | none =>
        rw [gridDet_exact q h, sign_scale _ _ (pow_pos (Filter.step_pos F 0) _)]
        simp [sign]
  · rfl

end Silmaril.Proofs.Numeric.Expansion.Geometry
