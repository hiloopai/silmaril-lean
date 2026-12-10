module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Fin.Basic
public import Silmaril.Numeric.Approx.Core.Defs

/-!
# Type II unums

Gustafson, *A Radical Approach to Computation with Real Numbers*, §§3.1, 3.4, 4.1–4.2.
The width is `n + 2`. Use the reals for the full model or the rationals for
executable endpoint arithmetic. See `docs/projects/systems/compositional-isa/unum-type-ii.md`.
-/

@[expose] public section

namespace Silmaril.Numeric.Unum.TypeII

/-- Number of codes in one quarter of the circle. -/
def quarter (n : Nat) : Nat := 2 ^ n

theorem quarter_pos (n : Nat) : 0 < quarter n := Nat.two_pow_pos n

theorem quarter_one_or_even (n : Nat) : quarter n = 1 ∨ quarter n % 2 = 0 := by
  cases n <;> simp [quarter, pow_succ]

/-- Unsigned reading of an entire word. Every bit pattern is used. -/
abbrev Word (n : Nat) := Fin (4 * quarter n)

/-- Finite exact points in increasing order. -/
abbrev Index (n : Nat) := Fin (2 * quarter n - 1)

variable {n : Nat}

theorem word_size (n : Nat) : 4 * quarter n = 2 ^ (n + 2) := by
  simp [quarter, pow_add, Nat.mul_comm]

def ofBits (b : BitVec (n + 2)) : Word n := b.toFin.cast (word_size n).symm

def toBits (w : Word n) : BitVec (n + 2) := .ofFin (w.cast (word_size n))

/-- Rotate by half a turn. Rank zero is infinity, followed by the negative ray. -/
def cut (w : Word n) : Word n :=
  if h : w.val < 2 * quarter n then ⟨w.val + 2 * quarter n, by omega⟩
  else ⟨w.val - 2 * quarter n, by omega⟩

/-- Advance in the positive circular direction, wrapping at the last code. -/
def next (w : Word n) : Word n :=
  if h : w.val + 1 < 4 * quarter n then ⟨w.val + 1, h⟩
  else ⟨0, by omega⟩

/-- The ordered u-lattice. For two bits it is empty. Otherwise it starts at one. -/
structure Env (K : Type*) [LinearOrder K] [One K] (n : Nat) where
  u : Fin (quarter n / 2) → K
  first : ∀ i, i.val = 0 → u i = 1
  increasing : StrictMono u

/-- One cell of the projective line. All ranges are open and exclude infinity. -/
inductive Cell (K : Type*) where
  | infinity
  | point (x : K)
  | below (hi : K)
  | between (lo hi : K)
  | above (lo : K)
  deriving DecidableEq

variable {K : Type*} [LinearOrder K]

/-- `none` is the single projective infinity. `some x` is a finite value. -/
def Cell.contains : Cell K → Option K → Prop
  | .infinity, none => True
  | .point a, some x => x = a
  | .below b, some x => x < b
  | .between a b, some x => a < x ∧ x < b
  | .above a, some x => a < x
  | _, _ => False

variable [Field K]

/-- Nonnegative exact points, starting at zero. Reflect the u-lattice at one
and take reciprocals on the lower half. One itself occurs only once. -/
def Env.magnitude (E : Env K n) (i : Fin (quarter n)) : K :=
  if h : i.val = 0 then 0
  else if h' : i.val < quarter n / 2 then
    (E.u ⟨quarter n / 2 - i.val, by omega⟩)⁻¹
  else
    E.u ⟨i.val - quarter n / 2, by have := quarter_one_or_even n; omega⟩

/-- Reflect the nonzero magnitudes at zero. -/
def Env.knot (E : Env K n) (i : Index n) : K :=
  if h : i.val < quarter n - 1 then
    -E.magnitude ⟨quarter n - 1 - i.val, by omega⟩
  else
    E.magnitude ⟨i.val - (quarter n - 1), by omega⟩

/-- At the cut, knot `i` has rank `2*i + 2`. The two exterior gaps
are rays on opposite sides of the same infinity. -/
def Env.atRank (E : Env K n) (r : Word n) : Cell K :=
  if h : r.val = 0 then .infinity
  else if h : r.val = 1 then .below (E.knot ⟨0, by omega⟩)
  else if h : r.val + 1 = 4 * quarter n then
    .above (E.knot ⟨2 * quarter n - 2, by omega⟩)
  else if h : r.val % 2 = 0 then
    .point (E.knot ⟨r.val / 2 - 1, by omega⟩)
  else
    .between (E.knot ⟨r.val / 2 - 1, by omega⟩) (E.knot ⟨r.val / 2, by omega⟩)

/-- Decode the original unsigned bit pattern. -/
def Env.decode (E : Env K n) (w : Word n) : Cell K := E.atRank (cut w)

/-- Search the open rank range from `2*lo` to `2*(lo + 2^d)`.
Its midpoint is an exact knot unless only the intervening gap remains. -/
def Env.bisect (E : Env ℚ n) (x : ℚ) (d lo : Nat)
    (h : lo + 2 ^ d ≤ 2 * quarter n) : Word n :=
  match d with
  | 0 => ⟨2 * lo + 1, by omega⟩
  | k + 1 =>
    let mid := lo + 2 ^ k
    have hm : lo < mid ∧ mid < 2 * quarter n := by
      have := Nat.two_pow_pos k
      rw [pow_succ] at h
      omega
    let y := E.knot ⟨mid - 1, by omega⟩
    if x < y then E.bisect x k lo (by omega)
    else if y < x then E.bisect x k mid (by rw [pow_succ] at h; omega)
    else ⟨2 * mid, by omega⟩

/-- Return the original word for the unique cell containing the rational input.
Lean's rational literal syntax works directly, e.g. `E.encode (-1.25e-1)`. -/
def Env.encode (E : Env ℚ n) (x : ℚ) : Word n :=
  cut (E.bisect x (n + 1) 0 (by simp [quarter, pow_succ, Nat.mul_comm]))

/-- Signed coefficient and signed decimal exponent, without intermediate rounding. -/
def Env.ofScaled (E : Env ℚ n) (m e : Int) : Word n :=
  E.encode (Exact.Decimal.ofScaled m e).toRat

/-- A rational u-lattice also defines a partition of the entire projective real line. -/
noncomputable def Env.real (E : Env ℚ n) : Env ℝ n where
  u i := Approx.toReal (E.u i)
  first i h := by rw [E.first i h]; exact Rat.cast_one
  increasing _ _ h := Rat.cast_lt.mpr (E.increasing h)

/-- Embed just the endpoints. Open cells then contain all intervening reals. -/
def Cell.real : Cell ℚ → Cell ℝ
  | .infinity => .infinity
  | .point a => .point (Approx.toReal a)
  | .below b => .below (Approx.toReal b)
  | .between a b => .between (Approx.toReal a) (Approx.toReal b)
  | .above a => .above (Approx.toReal a)

/-- Identify the two ends of the extended real line. -/
def project : EReal → Option ℝ
  | none => none
  | some none => none
  | some (some x) => some x

/-- Pull back projective membership along `project`. NaN is excluded. -/
instance : Approx.Enclosure (Cell ℝ) where
  enclose c := {v | match v with
    | .num x => c.contains (project x)
    | .nan => False}

instance : Approx.Enclosure (Cell ℚ) where
  enclose c := Approx.enclose c.real

end Silmaril.Numeric.Unum.TypeII
