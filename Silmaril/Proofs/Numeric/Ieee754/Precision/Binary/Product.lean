module

public import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Numeric.Ieee754.Std.CoreBridge
import Silmaril.Numeric.Ieee754.Precision.Thms

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Precision

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

theorem datum_finite {F : Interchange} {a : Binary F} {s : Bool} {x : ℚ}
    (h : a.datum = .fin s x) : F.fmt.grid.Rep x ∧ x ≤ F.fmt.maxFinite := by
  refine ⟨?_, CoreBridge.decode_fin_le F a.bits.toNat h⟩
  have hf : a.fields.frac < 2 ^ F.t := Nat.mod_lt _ (by positivity)
  unfold Binary.datum Interchange.decode at h
  split_ifs at h with hi hz
  · obtain ⟨-, rfl⟩ := Datum.fin.inj h
    refine ⟨_, _, ?_, ?_, rfl⟩
    · change a.fields.frac < 2 ^ (F.t + 1)
      rw [pow_succ]
      omega
    · simp [Grid.Admits, BinFormat.grid]
  · obtain ⟨-, rfl⟩ := Datum.fin.inj h
    refine ⟨_, _, ?_, ?_, rfl⟩
    · change 2 ^ F.t + a.fields.frac < 2 ^ (F.t + 1)
      rw [pow_succ]
      omega
    · simp [Grid.Admits, BinFormat.grid]
      omega

theorem mulWith_via_binary128 {a b : Binary64} {s t : Bool} {x y : ℚ}
    (ha : a.datum = .fin s x) (hb : b.datum = .fin t y) (first last : RoundingMode) :
    let wide := Binary.deliver .binary128 first (exactMul a.datum b.datum)
    wide.flags = {} ∧
      Binary.deliver .binary64 last (exactConvert wide.value.datum) = Binary.mulWith last a b := by
  obtain ⟨hx, hxm⟩ := datum_finite ha
  obtain ⟨hy, hym⟩ := datum_finite hb
  have h := (Silmaril.Numeric.Ieee754.Precision.mul_via_binary128 hx hy hxm hym s t
    .afterRounding first last).1
  let e := exactMul (.fin s x) (.fin t y)
  have hs := Binary.deliver_spec (F := .binary128) first e
  have hw := (deliver_iff .binary128 .afterRounding first e _ _).mp hs
  rw [h] at hw
  obtain ⟨hv, hf⟩ := Prod.mk.inj hw
  unfold Binary.mulWith
  rw [ha, hb]
  exact ⟨hf.symm, by rw [← hv]; rfl⟩

end Silmaril.Proofs.Numeric.Ieee754.Precision
