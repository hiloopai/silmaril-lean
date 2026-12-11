module

public import Silmaril.Numeric.Interval.Defs
public import Silmaril.Numeric.Approx.Formats.Thms
public import Silmaril.Numeric.Approx.Ball.Thms
import Mathlib.Tactic.Linarith


public section

namespace Silmaril.Proofs.Numeric.Interval

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Interval
open Silmaril.Numeric.Approx

variable {F G : Std.Interchange}

theorem normalize_mem {i : Interval F} {x : EReal} :
    i.normalize.ContainsExt x ↔ i.ContainsExt x := by
  cases i with
  | invalid | empty => rfl
  | cc l u =>
    have ok (h : (cc l u).ContainsExt x) :
        l.datum.compareValue u.datum = some .lt ∨ l.datum.compareValue u.datum = some .eq := by
      rw [← Formats.datum_orderedLT, ← Formats.datum_orderedEq, ← orderedLE_iff_lt_or_eq]
      change Value.ordered (· ≤ ·) (toValue l.datum) (.num x) ∧
        Value.ordered (· ≤ ·) (.num x) (toValue u.datum) at h
      unfold OrderedLE
      cases hl : toValue l.datum <;> cases hu : toValue u.datum <;>
        simp [hl, hu, Value.ordered] at h ⊢
      exact h.1.trans h.2
    constructor
    · simp only [normalize, ofBounds]
      split <;> simp [ContainsExt]
    · intro h
      rcases ok h with e | e <;> simpa [normalize, ofBounds, e] using h

theorem datum_infinity (F : Std.Interchange) (s : Bool) :
    (infinity F s).datum = .inf s :=
  (Binary.deliver_spec (F := F) .towardPositive (.inf s false)).1

theorem entire_mem (F : Std.Interchange) (x : EReal) : (entire F).ContainsExt x := by
  simp only [entire, ContainsExt, datum_infinity]
  exact ⟨bot_le, le_top⟩

theorem finite_mem {l u : Binary F} {s t : Bool} {a b : ℚ} {x : ℝ}
    (hl : l.datum = .fin s a) (hu : u.datum = .fin t b) :
    (cc l u).Contains x ↔ (Std.signed s a : ℝ) ≤ x ∧ x ≤ (Std.signed t b : ℝ) := by
  simp only [Contains, ContainsExt, hl, hu]
  exact and_congr EReal.coe_le_coe_iff EReal.coe_le_coe_iff

/-- Saturation occurs only on the inward-magnitude side. On the other side
overflow delivers the infinity in the requested direction. -/
theorem round_lower {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {f : Std.BinFormat} {s : Bool} {x : K} {d : Std.Datum} {fl : Flags}
    (h : Std.RoundSpec f .afterRounding .towardNegative s x d fl) :
    d = .inf true ∨ ∃ r, d = .fin s r ∧ (Std.signed s r : K) ≤ (if s then -x else x) := by
  obtain ⟨r, _, ⟨l, u, hl, hu, he⟩, _, rfl, _⟩ := h
  cases s
  · change (r : K) = l at he
    have bound := he.le.trans hl.2.1
    by_cases hov : f.maxFinite < r
    · right
      exact ⟨f.maxFinite, by simp [hov, Std.overflowResult], (Rat.cast_le.mpr hov.le).trans bound⟩
    · exact .inr ⟨r, ite_eq_right hov, bound⟩
  · change (r : K) = u at he
    by_cases hov : f.maxFinite < r
    · exact .inl (by simp [hov, Std.overflowResult])
    · right
      refine ⟨r, ite_eq_right hov, ?_⟩
      simpa [Std.signed] using neg_le_neg (hu.2.1.trans he.ge)

theorem round_upper {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {f : Std.BinFormat} {s : Bool} {x : K} {d : Std.Datum} {fl : Flags}
    (h : Std.RoundSpec f .afterRounding .towardPositive s x d fl) :
    d = .inf false ∨ ∃ r, d = .fin s r ∧ (if s then -x else x) ≤ (Std.signed s r : K) := by
  obtain ⟨r, _, ⟨l, u, hl, hu, he⟩, _, rfl, _⟩ := h
  cases s
  · change (r : K) = u at he
    by_cases hov : f.maxFinite < r
    · exact .inl (by simp [hov, Std.overflowResult])
    · exact .inr ⟨r, ite_eq_right hov, hu.2.1.trans he.ge⟩
  · change (r : K) = l at he
    have bound := he.le.trans hl.2.1
    by_cases hov : f.maxFinite < r
    · right
      refine ⟨f.maxFinite, by simp [hov, Std.overflowResult], ?_⟩
      simpa [Std.signed] using neg_le_neg ((Rat.cast_le.mpr hov.le).trans bound)
    · right
      refine ⟨r, ite_eq_right hov, ?_⟩
      simpa [Std.signed] using neg_le_neg bound

theorem lower_le {s : Bool} {q : ℚ} {d : Std.Datum} {fl : Flags} {x : EReal}
    (h : Std.RoundSpec F.fmt .afterRounding .towardNegative s q d fl)
    (hx : ((Std.signed s q : ℝ) : EReal) ≤ x) : OrderedLE d x := by
  rcases round_lower h with rfl | ⟨r, rfl, hr⟩
  · exact bot_le
  rw [Rat.cast_id] at hr
  exact (EReal.coe_le_coe (Rat.cast_le.mpr hr)).trans hx

theorem le_upper {s : Bool} {q : ℚ} {d : Std.Datum} {fl : Flags} {x : EReal}
    (h : Std.RoundSpec F.fmt .afterRounding .towardPositive s q d fl)
    (hx : x ≤ ((Std.signed s q : ℝ) : EReal)) : OrderedLE x d := by
  rcases round_upper h with rfl | ⟨r, rfl, hr⟩
  · exact le_top
  rw [Rat.cast_id] at hr
  exact hx.trans (EReal.coe_le_coe (Rat.cast_le.mpr hr))

private theorem signed_abs (q : ℚ) : Std.signed (decide (q < 0)) |q| = q := by
  by_cases h : q < 0
  · simp [Std.signed, h, abs_of_neg h]
  · simp [Std.signed, h, abs_of_nonneg (le_of_not_gt h)]

theorem ofRat_mem (F : Std.Interchange) {l u : ℚ} {x : ℝ}
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) : (ofRat F l u).Contains x := by
  rw [ofRat, ite_eq_left (Rat.cast_le.mp (hl.trans hu))]
  exact ⟨lower_le (Binary.ofRatWith_spec _ l) (by rw [signed_abs]; exact EReal.coe_le_coe hl),
    le_upper (Binary.ofRatWith_spec _ u) (by rw [signed_abs]; exact EReal.coe_le_coe hu)⟩

theorem convert_mem (G : Std.Interchange) {i : Interval F} {x : EReal}
    (h : i.ContainsExt x) : (i.convert G).ContainsExt x := by
  have hn := normalize_mem.mpr h
  unfold convert
  cases e : i.normalize <;> rw [e] at hn
  case invalid | empty => exact hn.elim
  case cc l u =>
    obtain ⟨hl, hu⟩ := hn
    constructor
    · have spec := Binary.convertWith_spec (G := G) .towardNegative l
      cases hd : l.datum <;> rw [hd] at hl spec
      case nan => exact hl.elim
      case inf => rwa [spec.1]
      case fin s m =>
        change Std.RoundSpec _ _ _ _ |m| _ _ at spec
        rw [abs_of_nonneg (F.encoding.decode_nonneg _ _ _ hd)] at spec
        exact lower_le spec hl
    · have spec := Binary.convertWith_spec (G := G) .towardPositive u
      cases hd : u.datum <;> rw [hd] at hu spec
      case nan => exact hu.elim
      case inf => rwa [spec.1]
      case fin s m =>
        change Std.RoundSpec _ _ _ _ |m| _ _ at spec
        rw [abs_of_nonneg (F.encoding.decode_nonneg _ _ _ hd)] at spec
        exact le_upper spec hu

theorem finiteBounds_mem {l u : Binary F} {a b : ℚ} {x : ℝ}
    (h : finiteBounds? l u = some (a, b)) :
    (cc l u).Contains x ↔ (a : ℝ) ≤ x ∧ x ≤ (b : ℝ) := by
  unfold finiteBounds? at h
  split at h
  · rename_i s m t n hl hu
    cases h
    exact finite_mem hl hu
  · contradiction

theorem ofBall_mem (F : Std.Interchange) {C R : Type*}
    [GeneralView C] [GeneralExactView C ℚ] [GeneralView R] [GeneralExactView R ℚ]
    {b : Ball C R} {q : Ball ℚ ℚ} {x : ℝ}
    (hq : b.toRat? = some q) (hx : Value.finite x ∈ enclose b) :
    (ofBall F b).Contains x := by
  rw [Ball.enclose_toRat? hq, Ball.mem_enclose_real] at hx
  change |x - (q.center : ℝ)| ≤ (q.radius : ℝ) at hx
  rw [abs_le] at hx
  simp only [ofBall, hq]
  apply ofRat_mem <;> push_cast <;> linarith [hx.1, hx.2]

theorem toBall_mem {i : Interval F} {q : Ball ℚ ℚ} {x : ℝ}
    (hq : i.toBall? = some q) :
    i.Contains x ↔ x ∈ (q.interpret toReal).points dist := by
  change i.ContainsExt x ↔ _
  rw [← normalize_mem]
  unfold toBall? at hq
  cases e : i.normalize <;> simp [e] at hq
  case cc l u =>
    cases hf : finiteBounds? l u with
    | none => simp [hf] at hq
    | some ab =>
      obtain ⟨a, b⟩ := ab
      simp [hf] at hq
      subst q
      change (cc l u).Contains x ↔ _
      rw [finiteBounds_mem hf, Ball.mem_points, Real.dist_eq]
      change _ ↔ |x - (((a + b) / 2 : ℚ) : ℝ)| ≤ (((b - a) / 2 : ℚ) : ℝ)
      push_cast
      rw [abs_le]
      constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

/-- With finite bounds the extended interpretation adds no elements. -/
theorem finiteBounds_ext {l u : Binary F} {a b : ℚ} {x : EReal}
    (h : finiteBounds? l u = some (a, b)) (hx : (cc l u).ContainsExt x) :
    ∃ r : ℝ, x = r ∧ (a : ℝ) ≤ r ∧ r ≤ (b : ℝ) := by
  unfold finiteBounds? at h
  split at h
  · rename_i s m t n hl hu
    cases h
    simp only [ContainsExt, hl, hu] at hx
    change ((Std.signed s m : ℝ) : EReal) ≤ x ∧ x ≤ ((Std.signed t n : ℝ) : EReal) at hx
    induction x with
    | bot => exact ((EReal.bot_lt_coe _).not_ge hx.1).elim
    | top => exact ((EReal.coe_lt_top _).not_ge hx.2).elim
    | coe r => exact ⟨r, rfl, EReal.coe_le_coe_iff.mp hx.1, EReal.coe_le_coe_iff.mp hx.2⟩
  · contradiction

theorem posInf_singleton (F : Std.Interchange) (x : EReal) :
    (cc (infinity F false) (infinity F false)).ContainsExt x ↔ x = ⊤ := by
  simp only [ContainsExt, datum_infinity]
  change (⊤ ≤ x ∧ x ≤ ⊤) ↔ _
  simp

end Silmaril.Proofs.Numeric.Interval
