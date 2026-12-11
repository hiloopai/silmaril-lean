module

public import Silmaril.Numeric.Unum.TypeII.Defs
public import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Proofs.Numeric.Unum.TypeII.Mapping
import Silmaril.Proofs.Numeric.Unum.TypeII.Observations
import Silmaril.Proofs.Numeric.Unum.TypeII.Encoding

/-! Circular order, the Type II partition, and its shared enclosure interpretation. -/

public section

namespace Silmaril.Numeric.Unum.TypeII

variable {n : Nat}

@[simp] theorem toBits_ofBits (b : BitVec (n + 2)) : toBits (ofBits b) = b := rfl

@[simp] theorem ofBits_toBits (w : Word n) : ofBits (toBits w) = w := rfl

@[simp] theorem cut_cut (w : Word n) : cut (cut w) = w :=
  Proofs.Numeric.Unum.TypeII.cut_cut w

theorem cut_next (w : Word n) : cut (next w) = next (cut w) :=
  Proofs.Numeric.Unum.TypeII.cut_next w

theorem cut_parity (w : Word n) : (cut w).val % 2 = w.val % 2 :=
  Proofs.Numeric.Unum.TypeII.cut_parity w

namespace Env

variable {K : Type*} [LinearOrder K] [Field K] (E : Env K n)

/-- Reflect positive indices around one to take reciprocals. -/
theorem magnitude_inv (i j : Fin (quarter n)) (h : i.val + j.val = quarter n) :
    E.magnitude i = (E.magnitude j)⁻¹ :=
  Proofs.Numeric.Unum.TypeII.magnitude_inv E i j h

theorem knot_neg (i j : Index n) (h : i.val + j.val = 2 * quarter n - 2) :
    E.knot i = -E.knot j :=
  Proofs.Numeric.Unum.TypeII.knot_neg E i j h

theorem atRank_point (i : Index n) (r : Word n) (h : r.val = 2 * i.val + 2) :
    E.atRank r = .point (E.knot i) :=
  Proofs.Numeric.Unum.TypeII.atRank_point E i r h

theorem atRank_between (i j : Index n) (r : Word n)
    (hij : j.val = i.val + 1) (h : r.val = 2 * i.val + 3) :
    E.atRank r = .between (E.knot i) (E.knot j) :=
  Proofs.Numeric.Unum.TypeII.atRank_between E i j r hij h

theorem decode_magnitude (i : Fin (quarter n)) (w : Word n) (h : w.val = 2 * i.val) :
    E.decode w = .point (E.magnitude i) :=
  Proofs.Numeric.Unum.TypeII.decode_magnitude E i w h

theorem decode_zero (w : Word n) (h : w.val = 0) : E.decode w = .point 0 := by
  rw [E.decode_magnitude ⟨0, quarter_pos n⟩ w h]
  rfl

/-- The environment supplies the exact values at these original unsigned codes. -/
theorem decode_u (i : Fin (quarter n / 2)) (w : Word n)
    (h : w.val = quarter n + 2 * i.val) : E.decode w = .point (E.u i) :=
  Proofs.Numeric.Unum.TypeII.decode_u E i w h

/-- Only the word with just the high bit set contains projective infinity. -/
theorem infinity_iff (w : Word n) :
    (E.decode w).contains none ↔ w.val = 2 * quarter n :=
  Proofs.Numeric.Unum.TypeII.infinity_iff E w

theorem decode_infinity_iff (w : Word n) : E.decode w = .infinity ↔ w.val = 2 * quarter n := by
  rw [← E.infinity_iff]
  cases E.decode w <;> simp [Cell.contains]

theorem point_iff (w : Word n) :
    (∃ x, E.decode w = .point x) ↔ w.val % 2 = 0 ∧ w.val ≠ 2 * quarter n :=
  Proofs.Numeric.Unum.TypeII.point_iff E w

variable [IsStrictOrderedRing K]

theorem magnitude_strictMono : StrictMono E.magnitude :=
  Proofs.Numeric.Unum.TypeII.magnitude_strictMono E

theorem knot_strictMono : StrictMono E.knot :=
  Proofs.Numeric.Unum.TypeII.knot_strictMono E

/-- At the cut, every finite member of an earlier cell precedes every member of a later one. -/
theorem ordered {u v : Word n} {x y : K}
    (hx : (E.decode u).contains (some x)) (hy : (E.decode v).contains (some y))
    (h : (cut u).val < (cut v).val) : x < y :=
  Proofs.Numeric.Unum.TypeII.ordered E (cut u) (cut v) x y hx hy h

theorem inhabited_cell (w : Word n) : ∃ x, (E.decode w).contains x :=
  Proofs.Numeric.Unum.TypeII.inhabited_cell E w

/-- Exactly one word contains each projective value, including infinity. -/
theorem partition (x : Option K) : ∃! w : Word n, (E.decode w).contains x :=
  Proofs.Numeric.Unum.TypeII.partition E x

theorem decode_injective : Function.Injective E.decode := by
  intro u v h
  obtain ⟨x, hx⟩ := E.inhabited_cell u
  exact (E.partition x).unique hx (h ▸ hx)

end Env

open Approx

theorem Env.decode_real (E : Env ℚ n) (w : Word n) : E.real.decode w = (E.decode w).real :=
  Proofs.Numeric.Unum.TypeII.decode_real E w

theorem Cell.real_contains (c : Cell ℚ) (x : Option ℚ) :
    c.real.contains (x.map toReal) ↔ c.contains x :=
  Proofs.Numeric.Unum.TypeII.real_contains c x

@[simp] theorem Cell.mem_finite (c : Cell ℝ) (x : ℝ) :
    Value.finite x ∈ enclose c ↔ c.contains (some x) := Iff.rfl

@[simp] theorem Cell.nan_not_mem (c : Cell ℝ) : WithNaN.nan ∉ enclose c := id

@[simp] theorem Cell.enclose_point (x : ℝ) : enclose (Cell.point x) = {Value.finite x} :=
  Proofs.Numeric.Unum.TypeII.enclose_point x

theorem Cell.enclose_infinity :
    enclose (Cell.infinity : Cell ℝ) = {Value.negInf, Value.posInf} :=
  Proofs.Numeric.Unum.TypeII.enclose_infinity

theorem Env.enclose_partition (E : Env ℝ n) (x : EReal) :
    ∃! w : Word n, WithNaN.num x ∈ enclose (E.decode w) :=
  E.partition (project x)

/-- Singleton extraction in the shared core is available exactly for finite exact words. -/
theorem Env.isPoint_iff (E : Env ℝ n) (w : Word n) :
    IsPoint (E.decode w) ↔ w.val % 2 = 0 ∧ w.val ≠ 2 * quarter n :=
  (Proofs.Numeric.Unum.TypeII.isPoint_iff _ (E.inhabited_cell w)).trans (E.point_iff w)

theorem Env.enclose_real (E : Env ℚ n) (w : Word n) :
    enclose (E.real.decode w) = enclose (E.decode w) := by
  rw [E.decode_real]
  rfl

theorem Env.isPoint_rat_iff (E : Env ℚ n) (w : Word n) :
    IsPoint (E.decode w) ↔ w.val % 2 = 0 ∧ w.val ≠ 2 * quarter n := by
  rw [IsPoint, ← E.enclose_real]
  exact E.real.isPoint_iff w

namespace Env

variable (E : Env ℚ n)

/-- Bisection returns precisely the word containing the input. -/
theorem encode_eq_iff (x : ℚ) (w : Word n) :
    E.encode x = w ↔ (E.decode w).contains (some x) :=
  Proofs.Numeric.Unum.TypeII.encode_eq_iff E x w

/-- Membership and uniqueness in the shared real-valued enclosure. -/
theorem encode_spec (x : ℚ) (w : Word n) :
    toValue x ∈ enclose (E.decode w) ↔ E.encode x = w :=
  ((E.decode w).real_contains (some x)).trans (E.encode_eq_iff x w).symm

theorem encode_mem (x : ℚ) : toValue x ∈ enclose (E.decode (E.encode x)) :=
  (E.encode_spec x _).2 rfl

@[simp] theorem encode_zero : (E.encode 0).val = 0 := by
  let w : Word n := ⟨0, by have := quarter_pos n; omega⟩
  rw [(E.encode_eq_iff 0 w).2 (by rw [E.decode_zero w rfl]; rfl)]

theorem encode_ne_infinity (x : ℚ) : (E.encode x).val ≠ 2 * quarter n := by
  intro h
  have hx := (E.encode_eq_iff x _).1 rfl
  simp [(E.decode_infinity_iff _).2 h, Cell.contains] at hx

theorem encode_point_iff (x : ℚ) :
    E.decode (E.encode x) = .point x ↔ ∃ i, E.knot i = x :=
  Proofs.Numeric.Unum.TypeII.encode_point_iff E x

theorem isPoint_encode_iff (x : ℚ) :
    IsPoint (E.decode (E.encode x)) ↔ ∃ i, E.knot i = x :=
  Proofs.Numeric.Unum.TypeII.isPoint_encode_iff E x

theorem encode_singleton_iff (x : ℚ) :
    enclose (E.decode (E.encode x)) = {toValue x} ↔ ∃ i, E.knot i = x := by
  refine ⟨fun h => (E.isPoint_encode_iff x).1 ⟨_, h⟩, fun h => ?_⟩
  rw [(E.encode_point_iff x).2 h]
  exact Cell.enclose_point (toReal x)

theorem encode_between_iff (x : ℚ) (i j : Index n) (hij : j.val = i.val + 1) :
    E.decode (E.encode x) = .between (E.knot i) (E.knot j) ↔ E.knot i < x ∧ x < E.knot j :=
  Proofs.Numeric.Unum.TypeII.encode_between_iff E x i j hij

theorem encode_below_iff (x : ℚ) (i : Index n) (hi : i.val = 0) :
    E.decode (E.encode x) = .below (E.knot i) ↔ x < E.knot i :=
  Proofs.Numeric.Unum.TypeII.encode_below_iff E x i hi

theorem encode_above_iff (x : ℚ) (i : Index n) (hi : i.val = 2 * quarter n - 2) :
    E.decode (E.encode x) = .above (E.knot i) ↔ E.knot i < x :=
  Proofs.Numeric.Unum.TypeII.encode_above_iff E x i hi

/-- Even the two unbounded output cells exclude both infinity observations and NaN. -/
theorem encode_only_finite (x : ℚ) (v : Value) (hv : v ∈ enclose (E.decode (E.encode x))) :
    IsFinite v :=
  Proofs.Numeric.Unum.TypeII.encode_only_finite E x v hv

theorem ofScaled_spec (m e : Int) (w : Word n) :
    toValue ((m : ℚ) * (10 : ℚ) ^ e) ∈ enclose (E.decode w) ↔ E.ofScaled m e = w :=
  E.encode_spec _ w

/-- The Boolean signs the exponent. The coefficient sign comes from unary minus. -/
theorem encode_scientific (m : Nat) (s : Bool) (e : Nat) :
    E.encode (OfScientific.ofScientific m s e) = E.ofScaled m (if s then -(e : Int) else e) := by
  rw [Rat.ofScientific_def']
  rfl

theorem encode_neg_scientific (m : Nat) (s : Bool) (e : Nat) :
    E.encode (-OfScientific.ofScientific m s e) =
      E.ofScaled (-(m : Int)) (if s then -(e : Int) else e) := by
  rw [Rat.ofScientific_def']
  simp only [ofScaled, Exact.Decimal.ofScaled, Exact.Decimal.toRat, Int.cast_neg,
    Int.cast_natCast, neg_mul]

end Env
end Silmaril.Numeric.Unum.TypeII
