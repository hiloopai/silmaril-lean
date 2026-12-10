module

public import Silmaril.Numeric.Approx.Constants.Defs
import Silmaril.Proofs.Numeric.Approx.Constants.Distance
import Silmaril.Numeric.Ieee754.Decimal.Thms

/-! # Nearest decimal values independent of cohort -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Constants

open Silmaril.Numeric.Approx.Constants
open Silmaril.Numeric.Ieee754

variable {F : DecimalFormat}

private theorem endpoint {x r : ℚ} (hx : 0 ≤ x)
    (hr : (Decimal.roundWith F .nearestTiesToEven false x).value.datum = .fin false r)
    (s : Bool) (n : Decimal.Number) (hn : F.Admits n) :
    |r - x| ≤ |Std.signed s n.value - x| := by
  obtain ⟨d, u, bracket, spec⟩ := Decimal.roundWith_spec (F := F) .nearestTiesToEven false x hx
  dsimp only at spec
  split at spec
  · rw [spec] at hr
    contradiction
  · rw [hr] at spec
    rw [(Std.Datum.fin.inj spec.1).2]
    obtain ⟨_, _, hd, hu, below, above, _⟩ := bracket
    have nonneg : 0 ≤ n.value := by unfold Decimal.Number.value Decimal.power; positivity
    exact (pick_le _ hd hu ((le_total n.value x).imp (below n hn) (above n hn))).trans
      (signed_le s hx nonneg)

theorem decimal_spec {i : Interval} {x : ℝ} (hx : i.Contains x) (h0 : 0 ≤ i.lo) {r : ℚ}
    (hl : (Decimal.roundWith F .nearestTiesToEven false i.lo).value.datum = .fin false r)
    (hu : (Decimal.roundWith F .nearestTiesToEven false i.hi).value.datum = .fin false r) :
    DecimalCorrect i x (Decimal.roundWith F .nearestTiesToEven false i.lo).value r := by
  refine ⟨hl, error hx r, nearest_of_datum Decimal.datum (fun _ => rfl) hl ?_⟩
  intro b s q hb
  cases b with
  | inf _ => contradiction
  | nan _ _ _ => contradiction
  | finite neg n valid =>
    obtain ⟨rfl, rfl⟩ := Std.Datum.fin.inj hb
    have h1 : 0 ≤ i.hi := h0.trans (Rat.cast_lt.mp (hx.1.trans hx.2)).le
    exact closer hx (endpoint h0 hl neg n valid.1) (endpoint h1 hu neg n valid.1)

private def decimalOK (i : Interval) (F : DecimalFormat) (a b : Std.Datum) : Bool :=
  match a with
  | .fin false r => decide (a = b ∧ i.error r ≤ 1 / (2 * (10 : ℚ) ^ (F.prec - 1)))
  | _ => false

private theorem agreement (c : Constant) (F : DecimalFormat) :
    decimalOK c.bounds F (c.decimal F).datum
      (Decimal.roundWith F .nearestTiesToEven false c.bounds.hi).value.datum = true := by
  cases c <;> cases F <;> decide +kernel

theorem constant_decimal (c : Constant) (F : DecimalFormat)
    (hx : c.bounds.Contains c.real) (hl : 0 ≤ c.bounds.lo) :
    ∃ r, DecimalCorrect c.bounds c.real (c.decimal F) r ∧
      |(r : ℝ) - c.real| < 1 / (2 * (10 : ℝ) ^ (F.prec - 1)) := by
  have h := agreement c F
  unfold decimalOK at h
  split at h
  · rename_i r hd
    obtain ⟨he, herr⟩ := of_decide_eq_true h
    refine ⟨r, decimal_spec hx hl hd (he.symm.trans hd), (error hx r).trans_le ?_⟩
    simpa using (Rat.cast_le (K := ℝ)).mpr herr
  · contradiction

end Silmaril.Proofs.Numeric.Approx.Constants
