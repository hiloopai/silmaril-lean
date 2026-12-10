module

import Silmaril.Numeric.Approx.Complex.Profiles.Thms
import Silmaril.Numeric.Approx.Constants.Thms
import Silmaril.Numeric.Approx.Integer.Formats.Thms
import Silmaril.Numeric.Approx.Integer.Posit.Thms
import Silmaril.Numeric.Approx.Literal.DoubleDouble.Thms
import Silmaril.Numeric.Approx.Literal.Posit.Thms
import Silmaril.Numeric.Approx.Spacing.Thms
import Silmaril.Numeric.Approx.Witness.NearestThms
import Silmaril.Numeric.Unum.TypeI.Binary.Thms
import Silmaril.Numeric.Unum.TypeI.Enclosure.Thms
import Silmaril.Numeric.Unum.TypeI.Literal.Thms
import Silmaril.Numeric.Unum.TypeII.Thms

/-! Client examples with the optional instances in scope. No public declarations. -/

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754
open Silmaril.Numeric.Approx.Constants (Constant)
open Silmaril.Numeric.Unum

/-! ## Real target → rational witness → closed ball -/

-- Only the midpoint is needed at runtime. Erasing the target does not supply a bound.
private def midpoint (c : Constant) : ErasedWitness ℚ ℝ :=
  ⟨c.bounds.midpoint, .mk c.real⟩

private theorem bounded (c : Constant) :
    Witness.Finite (midpoint c) (c.bounds.midpoint : ℝ) c.real (1 / 10 ^ 38) :=
  ⟨rfl, by simp [midpoint, toValue_of_real], c.midpoint_error.le⟩

private noncomputable def certified (c : Constant) : CertifiedBall dist (toReal (α := ℚ)) ℝ :=
  CertifiedBall.ofMem (Ball.mk (midpoint c).approx (1 / 10 ^ 38)) c.real (by
    change dist c.real (c.bounds.midpoint : ℝ) ≤ 1 / 10 ^ 38
    rw [Real.dist_eq, abs_sub_comm]
    exact (bounded c).bound)

example : Value.finite Real.pi ∈ enclose (certified .pi).toPreBall.stored :=
  (certified .pi).center_mem_enclose

-- For an arbitrary real this is an existence proof, with no computable choice of q.
example (x ε : ℝ) (h : 0 < ε) :
    ∃ q : ℚ, Witness.Finite (Witness.mk q x) q x ε := by
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn (lt_add_of_pos_right x h)
  exact ⟨q, rfl, rfl, by rw [abs_of_nonneg (sub_nonneg.mpr lo.le)]; linarith⟩

-- An exact cast preserves the observation and hence the error, for any real target.
example (w : Witness Dyadic ℝ) :
    Witness.error (w.map Exact.Dyadic.toDecimal id) = Witness.error w := rfl

-- In-range rational conversion supplies a real bound for the delivered word.
example (F : Std.Interchange) (q : ℚ) (h : |q| ≤ F.fmt.maxFinite) :
    ∃ a, Witness.Finite (Witness.mk (Binary.ofRatWith (F := F) .nearestTiesToEven q).value q)
      a q (Precision.errorBound F.fmt |q|) := by
  obtain ⟨_, a, he, hv, hb⟩ := (Formats.binary_error F).real h
  cases Option.some.inj he
  exact ⟨a, hv, rfl, hb⟩

/-! ## One token, several destinations -/

private def tenth : Literal := ⟨true, 1, true, 1⟩

-- The exact decimal is available even though the dyadic cast fails.
example : tenth.Contains tenth.exact ∧ Exact.Dyadic.ofRat? tenth.value = none :=
  ⟨tenth.contains_exact, by decide +kernel⟩

-- The radius in binary16 subnormal units rounds up from 409.6 to 410.
example : ∃ b, tenth.binaryBall? .binary16 (-0.1 : Binary16) = some b ∧
    b.radius.bits.toNat = 410 ∧ tenth.Contains b := by
  have h : ((tenth.binaryBall? .binary16 (-0.1 : Binary16)).map fun b => b.radius.bits.toNat) =
      some 410 := by decide +kernel
  obtain ⟨b, hb, hr⟩ := Option.map_eq_some_iff.mp h
  exact ⟨b, hb, hr, tenth.binaryBall?_sound hb⟩

-- A Type I literal encloses the target directly. The ubit denotes a gap here.
example : tenth.Contains (-0.1 : TypeI.Word ⟨2, 2⟩) ∧
    (-0.1 : TypeI.Word ⟨2, 2⟩).kind = .gap :=
  ⟨TypeI.Word.notation_contains _ tenth, by decide +kernel⟩

-- Type II chooses a containing cell on the caller's lattice.
example {n : Nat} (E : TypeII.Env ℚ n) :
    tenth.Contains (E.decode (E.encode tenth.value)) := E.encode_mem _

-- A nonzero tight radius for the rounded posit rules out *every* exact encoding.
private theorem positRadius :
    (tenth.ball? (-0.1 : TypeIII.Posit 8)).map Ball.radius = some (1 / 640) := by decide +kernel

example : ¬ Representable (TypeIII.Posit 8) (Value.finite tenth.value) := by
  obtain ⟨b, hb, hr⟩ := Option.map_eq_some_iff.mp positRadius
  rw [← tenth.posit_ball_zero_iff hb, hr]
  decide +kernel

/-! ## Transferring IEEE observations -/

-- A copied word gives the singleton of the *stored* value, including specials.
example {F : Std.Interchange} (x : Binary F) :
    enclose (TypeI.Word.ofBinary (TypeI.Env.forFormat_fits F) x) = {toValue x} := by
  rw [TypeI.Word.enclose_ofBinary, Formats.binary_value]
  cases x.datum with
  | inf s => cases s <;> rfl
  | fin _ _ | nan _ => rfl

-- At one, the ubit opens the gap of width 1/1024 to the next binary16 value.
private def one : Binary16 := ⟨0x3c00⟩

example : Spacing.gapUp one = some (1 / 1024) := by decide +kernel

example : enclose {TypeI.Word.ofBinary (TypeI.Env.forFormat_fits .binary16) one with ubit := true} =
    Value.finite '' Set.Ioo ((1 : ℚ) : ℝ) ((1025 / 1024 : ℚ) : ℝ) :=
  TypeI.Word.enclose_adjacent _ one ⟨0x3c01⟩ (s := false) (a := 1) (b := 1025 / 1024)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Instance checks under joint imports -/

example (w : ErasedWitness Binary16 ℝ) :
    toValue (toGeneralExact w : General Dyadic) = toValue (toGeneralExact w : General Exact.Decimal) :=
  (GeneralExactView.coherent (κ := Dyadic) w).trans (GeneralExactView.coherent (κ := Exact.Decimal) w).symm

example (z : ℤ) : OrderedEq (z : Dyadic) (z : Exact.Decimal) :=
  (orderedEq_iff _ _).mpr ⟨(dyadic_intEmbedding z).trans (decimal_intEmbedding z).symm, not_isNaN _⟩

example : Rect.contains (Ball.mk (0.0 : Rect ℚ) 0.5) rect[-0.3, 0.4] = true := by
  decide +kernel
