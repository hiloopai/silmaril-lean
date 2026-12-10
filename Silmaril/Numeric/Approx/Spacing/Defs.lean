module

public import Silmaril.Numeric.Approx.Formats.Defs
public import Silmaril.Numeric.Unum.TypeIII.Defs

/-! Optional spacing of distinct finite rational observations. -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Spacing

open Ieee754

/-- Neighbors are values. Signed zeros and different encodings of one value coincide. -/
structure Sample where
  value : ℚ
  step : ℚ
  lower : Option ℚ
  upper : Option ℚ
  deriving DecidableEq, Repr

/-- Only discrete carriers opt in. Nonfinite inputs have no sample. -/
class FiniteGrid (α : Type*) where
  sample? : α → Option Sample

export FiniteGrid (sample?)

variable {α : Type*}

def ulpAt [FiniteGrid α] (x : α) : Option ℚ := (sample? x).map Sample.step

def gapDown [FiniteGrid α] (x : α) : Option ℚ :=
  (sample? x).bind fun s => s.lower.map (s.value - ·)

def gapUp [FiniteGrid α] (x : α) : Option ℚ :=
  (sample? x).bind fun s => s.upper.map (· - s.value)

/-- Supply a candidate encoding of one. Reject rounded / saturated literals. -/
def epsilon? [FiniteGrid α] (one : α) : Option ℚ :=
  (sample? one).bind fun s => if s.value = 1 then s.upper.map (· - 1) else none

def Adjacent {β : Type*} [LinearOrder β] (S : β → Prop) (x y : β) : Prop :=
  S x ∧ S y ∧ x < y ∧ ∀ z, S z → z ≤ x ∨ y ≤ z

def Sample.Correct (s : Sample) (S : ℚ → Prop) : Prop :=
  S s.value ∧ 0 < s.step ∧
  (match s.lower with
   | some l => Adjacent S l s.value
   | none => ∀ z, S z → s.value ≤ z) ∧
  (match s.upper with
   | some u => Adjacent S s.value u
   | none => ∀ z, S z → z ≤ s.value)

def Image (read : α → Option ℚ) (q : ℚ) : Prop := ∃ a, read a = some q

def Lawful [FiniteGrid α] (read : α → Option ℚ) : Prop :=
  ∀ a, (sample? a).map Sample.value = read a ∧
    ∀ s, sample? a = some s → s.Correct (Image read)

/-- Finite part of the coherent rational observation, including rational zero. -/
def read? [GeneralView α] [GeneralExactView α ℚ] (x : α) : Option ℚ :=
  match toGeneralExact (κ := ℚ) x with
  | .num (.some (.some q)) => some q
  | _ => none

class LawfulGrid (α : Type*) [GeneralView α] [GeneralExactView α ℚ] [FiniteGrid α] : Prop where
  lawful : Lawful (read? (α := α))

def Sample.reflect (s : Sample) : Sample :=
  ⟨-s.value, s.step, s.upper.map Neg.neg, s.lower.map Neg.neg⟩

/-- An integer interval in increasing value order. Only in-range indices are queried.
Use the outward gap as step, falling back to the inward gap at a finite endpoint. -/
def indexed (lo hi : ℤ) (v : ℤ → ℚ) (i : ℤ) : Sample :=
  let x := v i
  let l := if lo < i then some (v (i - 1)) else none
  let u := if i < hi then some (v (i + 1)) else none
  let step := if i < hi ∧ (0 ≤ x ∨ i = lo) then v (i + 1) - x else x - v (i - 1)
  ⟨x, step, l, u⟩

instance {F : FixedPoint.Format} : FiniteGrid (FixedPoint.Number F) where
  sample? x := some (indexed F.storage.minValue F.storage.maxValue
    (fun i => i * F.step) x.raw)

/-- Gradual underflow, with at least one fractional digit and one in the normal range. -/
structure Radix extends Formats.Floating where
  precision_ge : 2 ≤ precision
  emin_le : emin ≤ 0
  emax_ge : 0 ≤ emax

namespace Radix

def binary (f : Std.BinFormat) : Radix :=
  ⟨.binary f, f.two_le_prec, by change 1 - (f.emax : ℤ) ≤ 0; have := f.one_le_emax; omega,
    by change 0 ≤ (f.emax : ℤ); omega⟩

def decimal (f : DecimalFormat) : Radix :=
  ⟨.decimal f, by cases f <;> decide, by cases f <;> decide, by cases f <;> decide⟩

variable (g : Radix)

abbrev base : ℕ := g.radix
def digits : ℕ := g.precision - 1
abbrev power := g.toFloating.quantum
def leading : ℕ := g.base ^ g.digits
abbrev limit := g.toFloating.limit
abbrev lo := g.toFloating.qmin
abbrev hi := g.toFloating.qmax
abbrev maxFinite := g.toFloating.maxFinite
abbrev minNormal := g.toFloating.minNormal
def minSubnormal : ℚ := g.power g.lo
def epsilon : ℚ := g.power (-(g.digits : ℤ))
def unitRoundoff : ℚ := g.epsilon / 2

/-- For nearest rounding of an exact nonnegative magnitude in the finite range. -/
def errorBound (x : ℚ) : ℚ :=
  if x < g.minNormal then g.minSubnormal / 2 else x * g.unitRoundoff

/-- Unbounded above, like the magnitude grids used to decide overflow. -/
def Rep (x : ℚ) : Prop :=
  ∃ n : ℕ, ∃ e : ℤ, n < g.limit ∧ g.lo ≤ e ∧ x = n * g.power e

def Contains (x : ℚ) : Prop := g.Rep |x| ∧ |x| ≤ g.maxFinite

/-- Finest quantum exponent for a magnitude. -/
def exponent (x : ℚ) : ℤ :=
  if x = 0 then g.lo else max g.lo (Int.log g.base x - g.digits)

/-- At the first value of a new binade / decade the lower gap can be smaller. -/
def magnitude (x : ℚ) : Sample :=
  let q := g.exponent x
  let step := g.power q
  let back := if g.lo < q ∧ x = g.leading * step then g.power (q - 1) else step
  ⟨x, step, some (x - back), if x < g.maxFinite then some (x + step) else none⟩

/-- Expects a representable signed value. -/
def sample (x : ℚ) : Sample :=
  if x < 0 then (g.magnitude (-x)).reflect else g.magnitude x

def ExtendedContains : Extended ℚ → Prop
  | .some (.some x) => g.Contains x
  | _ => True

/-- Strict higher value for a grid extended by both infinities. Expects an on-grid input.
NaN and positive infinity have no strict successor. -/
def nextUp? : General ℚ → Option (Extended ℚ)
  | .num .none => some (Extended.finite (-g.maxFinite))
  | .num (.some (.some x)) => some ((g.sample x).upper.elim ⊤ Extended.finite)
  | _ => none

/-- Strict lower value, with the same domain as `nextUp?`. -/
def nextDown? : General ℚ → Option (Extended ℚ)
  | .num (.some .none) => some (Extended.finite g.maxFinite)
  | .num (.some (.some x)) => some ((g.sample x).lower.elim ⊥ Extended.finite)
  | _ => none

end Radix

/-- Classify a stored finite floating value. Fixed grids and special values have no result. -/
def isSubnormal? [GeneralView α] [GeneralExactView α ℚ] [Formats.HasFormat α]
    (a : α) : Option Bool :=
  match Formats.format α with
  | .floating f => (read? a).map fun x => decide (0 < |x| ∧ |x| < f.minNormal)
  | .quantized _ => none

@[instance_reducible]
def floatingGrid [GeneralView α] [GeneralExactView α ℚ] (g : Radix) : FiniteGrid α :=
  ⟨fun x => (read? x).map g.sample⟩

instance {F : Std.Interchange} : FiniteGrid (Binary F) := floatingGrid (.binary F.fmt)
instance {F : DecimalFormat} : FiniteGrid (Decimal F) := floatingGrid (.decimal F)
instance : FiniteGrid F32 := floatingGrid (.binary .binary32)
instance : FiniteGrid F64 := floatingGrid (.binary .binary64)
instance : FiniteGrid Formats.Supported80 := floatingGrid (.binary .x87Extended)

open Unum.TypeIII

/-- The least signed word is NaR. All remaining indices denote finite values. -/
def positMax (n : ℕ) : ℤ := 2 ^ (n - 1) - 1

/-- For use on the finite interval only. -/
def positValue {n : ℕ} (h : 2 ≤ n) (i : ℤ) : ℚ :=
  (read? (⟨BitVec.ofInt n i, h⟩ : Posit n)).getD 0

instance {n : ℕ} : FiniteGrid (Posit n) where
  sample? p := (read? p).map fun _ =>
    indexed (-positMax n) (positMax n) (positValue p.valid) p.bits.toInt

end Silmaril.Numeric.Approx.Spacing
