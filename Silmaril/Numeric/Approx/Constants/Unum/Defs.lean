module

public import Silmaril.Numeric.Approx.Constants.Defs
public import Silmaril.Numeric.Unum.TypeI.Literal.Defs
public import Silmaril.Numeric.Unum.TypeII.Defs
public import Silmaril.Numeric.Unum.TypeIII.Defs

/-! # Open interval certificates for set-valued unums -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Constants.Interval

open Silmaril.Numeric.Unum

/-- The entire nonempty open interval is enclosed, including irrational members. -/
structure Covered {α : Type*} [Enclosure α] (i : Interval) (a : α) : Prop where
  ordered : i.lo < i.hi
  mem : ∀ {x : ℝ}, i.Contains x → Value.finite x ∈ enclose a

/-- Compare the magnitude endpoints in increasing order, reversing negative intervals. -/
def fitsTypeI {E : TypeI.Env} (i : Interval) (w : TypeI.Word E) : Bool :=
  let lo := if w.sign then -i.hi else i.lo
  let hi := if w.sign then -i.lo else i.hi
  decide (w.near.toRat ≤ lo ∧ (w.kind = .ray ∨ w.kind = .gap ∧ hi ≤ w.far.toRat))

/-- The midpoint locates a maximum-width candidate. Only a covering gap or ray can pass. -/
def typeI? (i : Interval) (E : TypeI.Env) : Option (TypeI.Word E) :=
  let w := TypeI.Word.ofRat E i.midpoint
  if i.lo < i.hi ∧ i.fitsTypeI w then some w else none

def fitsTypeII (i : Interval) : TypeII.Cell ℚ → Bool
  | .below b => decide (i.hi ≤ b)
  | .between a b => decide (a ≤ i.lo ∧ i.hi ≤ b)
  | .above a => decide (a ≤ i.lo)
  | .point _ | .infinity => false

/-- A Type II word must be interpreted using this same rational lattice. -/
def typeII? {n : ℕ} (i : Interval) (E : TypeII.Env ℚ n) : Option (TypeII.Word n) :=
  let w := E.encode i.midpoint
  if i.lo < i.hi ∧ i.fitsTypeII (E.decode w) then some w else none

end Silmaril.Numeric.Approx.Constants.Interval

namespace Silmaril.Numeric.Approx.Constants

open Silmaril.Numeric.Unum.TypeIII

/-- Interior of a positive posit's standard rounding cell, including saturation.
The appended-bit boundaries can differ from the arithmetic midpoints. -/
structure PositInterior (n k : ℕ) (x : ℝ) : Prop where
  pos : 0 < x
  first : 1 ≤ k
  last : k ≤ Posit.lastPayload n
  lower : 1 < k → (Posit.threshold n false (k - 1) : ℝ) < x
  upper : k < Posit.lastPayload n → x < (Posit.threshold n false k : ℝ)

namespace Interval

/-- The excluded endpoints may lie exactly at a decision threshold. -/
def PositOK (i : Interval) (n k : ℕ) : Prop :=
  0 ≤ i.lo ∧ i.lo < i.hi ∧ 1 ≤ k ∧ k ≤ Posit.lastPayload n ∧
    (1 < k → Posit.threshold n false (k - 1) ≤ i.lo) ∧
    (k < Posit.lastPayload n → i.hi ≤ Posit.threshold n false k)

instance (i : Interval) (n k : ℕ) : Decidable (i.PositOK n k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Zero competes for minimum absolute error even in the minPos saturation cell. -/
def predecessor (n k : ℕ) : ℚ := if k = 1 then 0 else Posit.valueAt n false (k - 1)

/-- Independent absolute-distance check for any positive candidate. -/
def PositBest (i : Interval) (n k : ℕ) : Prop :=
  i.lo < i.hi ∧ 1 ≤ k ∧ k ≤ Posit.lastPayload n ∧
    predecessor n k + Posit.valueAt n false k ≤ 2 * i.lo ∧
    (k < Posit.lastPayload n → 2 * i.hi ≤ Posit.valueAt n false k + Posit.valueAt n false (k + 1))

instance (i : Interval) (n k : ℕ) : Decidable (i.PositBest n k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Find the candidate by the standard rational rounder, then verify the full interval. -/
def posit? {n : ℕ} (i : Interval) (h : 2 ≤ n) : Option (Posit n) :=
  let p := Posit.roundRat h i.midpoint
  if i.PositOK n p.bits.toNat then some p else none

end Interval

/-- Standard rounding plus absolute error at the decoded value. Optimality is separate. -/
structure PositCorrect {n : ℕ} (i : Interval) (x : ℝ) (p : Posit n) : Prop where
  interior : PositInterior n p.bits.toNat x
  decoded : p.toRat? = some (Posit.valueAt n false p.bits.toNat)
  error : |(Posit.valueAt n false p.bits.toNat : ℝ) - x| <
    (i.error (Posit.valueAt n false p.bits.toNat) : ℝ)

/-- Widths checked for every named constant. Other widths can use `Interval.posit?`. -/
def positWidths : List ℕ := [8, 16, 32, 64, 128]

/-- At these widths the standard rational rounder passes both real interval checks. -/
def Constant.posit (c : Constant) (n : ℕ) (hn : n ∈ positWidths := by decide) : Posit n :=
  Posit.roundRat (by simp [positWidths] at hn; omega) c.bounds.midpoint

/-- Sample Type I environments checked at maximum field widths. -/
def typeIEnvs : List Silmaril.Numeric.Unum.TypeI.Env := [⟨1, 1⟩, ⟨2, 3⟩, ⟨3, 5⟩, ⟨4, 6⟩]

end Silmaril.Numeric.Approx.Constants
