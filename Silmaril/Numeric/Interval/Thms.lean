module

public import Silmaril.Numeric.Interval.Defs
public import Silmaril.Numeric.Approx.Formats.Thms
public import Silmaril.Numeric.Approx.Ball.Thms

import Silmaril.Proofs.Numeric.Interval.Core

/-! # Directed IEEE interval bounds -/

public section

namespace Silmaril.Numeric.Interval

open Ieee754 Approx

variable {F G : Std.Interchange}

theorem normalize_mem {i : Interval F} {x : EReal} :
    i.normalize.ContainsExt x ↔ i.ContainsExt x :=
  Proofs.Numeric.Interval.normalize_mem

theorem datum_infinity (F : Std.Interchange) (s : Bool) :
    (infinity F s).datum = .inf s :=
  Proofs.Numeric.Interval.datum_infinity F s

theorem entire_mem (F : Std.Interchange) (x : EReal) : (entire F).ContainsExt x :=
  Proofs.Numeric.Interval.entire_mem F x

theorem finite_mem {l u : Binary F} {s t : Bool} {a b : ℚ} {x : ℝ}
    (hl : l.datum = .fin s a) (hu : u.datum = .fin t b) :
    (cc l u).Contains x ↔ (Std.signed s a : ℝ) ≤ x ∧ x ≤ (Std.signed t b : ℝ) :=
  Proofs.Numeric.Interval.finite_mem hl hu

/-- Saturation occurs only on the inward-magnitude side. On the other side
overflow delivers the infinity in the requested direction. -/
theorem round_lower {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {f : Std.BinFormat} {s : Bool} {x : K} {d : Std.Datum} {fl : Flags}
    (h : Std.RoundSpec f .afterRounding .towardNegative s x d fl) :
    d = .inf true ∨ ∃ r, d = .fin s r ∧ (Std.signed s r : K) ≤ (if s then -x else x) :=
  Proofs.Numeric.Interval.round_lower h

theorem round_upper {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
    {f : Std.BinFormat} {s : Bool} {x : K} {d : Std.Datum} {fl : Flags}
    (h : Std.RoundSpec f .afterRounding .towardPositive s x d fl) :
    d = .inf false ∨ ∃ r, d = .fin s r ∧ (if s then -x else x) ≤ (Std.signed s r : K) :=
  Proofs.Numeric.Interval.round_upper h

theorem lower_le {s : Bool} {q : ℚ} {d : Std.Datum} {fl : Flags} {x : EReal}
    (h : Std.RoundSpec F.fmt .afterRounding .towardNegative s q d fl)
    (hx : ((Std.signed s q : ℝ) : EReal) ≤ x) : OrderedLE d x :=
  Proofs.Numeric.Interval.lower_le h hx

theorem le_upper {s : Bool} {q : ℚ} {d : Std.Datum} {fl : Flags} {x : EReal}
    (h : Std.RoundSpec F.fmt .afterRounding .towardPositive s q d fl)
    (hx : x ≤ ((Std.signed s q : ℝ) : EReal)) : OrderedLE x d :=
  Proofs.Numeric.Interval.le_upper h hx

theorem ofRat_mem (F : Std.Interchange) {l u : ℚ} {x : ℝ}
    (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) : (ofRat F l u).Contains x :=
  Proofs.Numeric.Interval.ofRat_mem F hl hu

theorem convert_mem (G : Std.Interchange) {i : Interval F} {x : EReal}
    (h : i.ContainsExt x) : (i.convert G).ContainsExt x :=
  Proofs.Numeric.Interval.convert_mem G h

theorem finiteBounds_mem {l u : Binary F} {a b : ℚ} {x : ℝ}
    (h : finiteBounds? l u = some (a, b)) :
    (cc l u).Contains x ↔ (a : ℝ) ≤ x ∧ x ≤ (b : ℝ) :=
  Proofs.Numeric.Interval.finiteBounds_mem h

theorem ofBall_mem (F : Std.Interchange) {C R : Type*}
    [GeneralView C] [GeneralExactView C ℚ] [GeneralView R] [GeneralExactView R ℚ]
    {b : Ball C R} {q : Ball ℚ ℚ} {x : ℝ}
    (hq : b.toRat? = some q) (hx : Value.finite x ∈ enclose b) :
    (ofBall F b).Contains x :=
  Proofs.Numeric.Interval.ofBall_mem F hq hx

theorem toBall_mem {i : Interval F} {q : Ball ℚ ℚ} {x : ℝ}
    (hq : i.toBall? = some q) :
    i.Contains x ↔ x ∈ (q.interpret toReal).points dist :=
  Proofs.Numeric.Interval.toBall_mem hq

/-- With finite bounds the extended interpretation adds no elements. -/
theorem finiteBounds_ext {l u : Binary F} {a b : ℚ} {x : EReal}
    (h : finiteBounds? l u = some (a, b)) (hx : (cc l u).ContainsExt x) :
    ∃ r : ℝ, x = r ∧ (a : ℝ) ≤ r ∧ r ≤ (b : ℝ) :=
  Proofs.Numeric.Interval.finiteBounds_ext h hx

theorem posInf_singleton (F : Std.Interchange) (x : EReal) :
    (cc (infinity F false) (infinity F false)).ContainsExt x ↔ x = ⊤ :=
  Proofs.Numeric.Interval.posInf_singleton F x

end Silmaril.Numeric.Interval
