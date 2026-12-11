module

public import Silmaril.Numeric.Ieee754.DoubleDouble.Packed.Defs
import Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Thms
import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Numeric.EFT.Add.Thms

/-! Bitwise agreement of a guarded FastTwoSum with reference normalization. -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.DoubleDouble.Packed

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.DoubleDouble
open Silmaril.Numeric.Ieee754.DoubleDouble.Packed

private theorem value_canonical (x : Binary64) : value? (canonicalZero x) = value? x := by
  unfold canonicalZero
  split
  · subst x
    decide +kernel
  · rfl

private theorem unpack {x : Binary64} {q : ℚ} (hx : value? x = some q) :
    ∃ s m, x.datum = .fin s m ∧ Std.signed s m = q := by
  unfold value? at hx
  split at hx
  · rename_i s m hd
    exact ⟨s, m, hd, Option.some.inj hx⟩
  · contradiction

-- When a nonzero input cannot round to zero, only the exact zero sign
-- distinguishes this packed delivery from rational nearest-even conversion.
private theorem canonical_delivery {x : Binary64} {q : ℚ} (s : Bool)
    (hx : x = (Binary.deliver .binary64 .nearestTiesToEven (Std.ofSigned q s)).value)
    (hz : value? x = some 0 → q = 0) : canonicalZero x = rn q := by
  by_cases hq : q = 0
  · rw [hx, hq]
    cases s <;> decide +kernel
  · have hn : x ≠ ⟨0x8000000000000000#_⟩ := by
      intro he
      apply hq
      apply hz
      rw [he]
      decide +kernel
    rw [canonicalZero, ite_eq_right hn, hx, Std.ofSigned, ite_eq_right hq]
    rfl

private theorem canonical_add {x y : Binary64} {a b : ℚ}
    (hx : value? x = some a) (hy : value? y = some b)
    (hz : value? (x + y) = some 0 → a + b = 0) :
    canonicalZero (x + y) = rn (a + b) := by
  obtain ⟨s, m, hd, rfl⟩ := unpack hx
  obtain ⟨t, n, he, rfl⟩ := unpack hy
  apply canonical_delivery (Std.sumZeroSign .nearestTiesToEven s t) _ hz
  rw [← Binary.addWith_rne, Binary.addWith, hd, he]
  rfl

private theorem canonical_sub {x y : Binary64} {a b : ℚ}
    (hx : value? x = some a) (hy : value? y = some b)
    (hz : value? (x - y) = some 0 → a - b = 0) :
    canonicalZero (x - y) = rn (a - b) := by
  obtain ⟨s, m, hd, rfl⟩ := unpack hx
  obtain ⟨t, n, he, rfl⟩ := unpack hy
  have ht : -Std.signed t n = Std.signed (!t) n := by cases t <;> simp [Std.signed]
  apply canonical_delivery (Std.sumZeroSign .nearestTiesToEven s (!t)) _ hz
  rw [← Binary.subWith_rne, Binary.subWith, hd, he, sub_eq_add_neg, ht]
  rfl

private theorem value_eq (x : Binary64) : EFT.Add.value? x = value? x := rfl

private theorem high (x y : Binary64) : (EFT.Add.fastTwoSum x y).hi = x + y := rfl

private theorem low (x y : Binary64) : (EFT.Add.fastTwoSum x y).lo = y - (x + y - x) := rfl

private theorem words {x y : Binary64} {a b h : ℚ} (hx : value? x = some a)
    (hy : value? y = some b) (ho : |b| ≤ |a|) (hs : value? (x + y) = some h) :
    let s := EFT.Add.fastTwoSum x y
    canonicalZero s.hi = rn (a + b) ∧ canonicalZero s.lo = rn (a + b - h) := by
  dsimp only
  rw [high, low]
  have ha := (value_eq _).trans hx
  have hb := (value_eq _).trans hy
  constructor
  · apply canonical_add hx hy
    intro hz
    -- A zero head leaves the entire sum in the representable tail.
    -- Nearest rounding to zero must therefore have been exact.
    rw [← value_eq] at hz
    have hl := EFT.Add.fastTwoSum_exact ha hb ho hz
    rw [sub_zero] at hl
    have hr := (EFT.Add.add_rounded ha hb hz).nearest (EFT.Add.value_spec hl).1
    simpa using hr
  · rw [← value_eq] at hs
    have hv := EFT.Add.recover_exact ha hb ho hs
    have hl := EFT.Add.fastTwoSum_exact ha hb ho hs
    rw [value_eq] at hv
    rw [value_eq, low] at hl
    have he : b - (h - a) = a + b - h := by ring
    rw [← he]
    apply canonical_sub hy hv
    intro hz
    rw [he]
    exact Option.some.inj (hl.symm.trans hz)

private theorem guarded {x : DoubleDouble} {a b h : ℚ} (ha : value? x.hi = some a)
    (hb : value? x.lo = some b) (ho : |b| ≤ |a|) (hs : value? (x.hi + x.lo) = some h) :
    ∃ z, tryNormalize? x = some z ∧ x.normalize? = some z := by
  let s := EFT.Add.fastTwoSum x.hi x.lo
  have hs' : value? (EFT.Add.fastTwoSum x.hi x.lo).hi = some h := by rwa [high]
  let z := DoubleDouble.mk (canonicalZero s.hi) (canonicalZero s.lo)
  have ht : tryNormalize? x = some z := by
    simp [tryNormalize?, ha, hb, ho, hs', s, z]
  obtain ⟨hi, lo⟩ := words ha hb ho hs
  have hh : value? (rn (a + b)) = some h := by rwa [← hi, value_canonical]
  have hx : x.toRat? = some (a + b) := toRat?_eq_some_iff.mpr ⟨a, b, ha, hb, rfl⟩
  refine ⟨z, ht, ?_⟩
  unfold z s
  rw [hi, lo]
  exact (normalize_exact hx hh).1

theorem tryNormalize_of_le {x : DoubleDouble} {a b : ℚ} (ha : value? x.hi = some a)
    (hb : value? x.lo = some b) (ho : |b| ≤ |a|) (hm : |a + b| ≤ Std.Interchange.binary64.fmt.maxFinite) :
    ∃ z, tryNormalize? x = some z ∧ x.normalize? = some z := by
  obtain ⟨h, hh⟩ := EFT.Add.add_finite_of_le ((value_eq _).trans ha) ((value_eq _).trans hb) hm
  exact guarded ha hb ho ((value_eq _).symm.trans hh)

theorem tryNormalize_iff (x : DoubleDouble) :
    (∃ z, tryNormalize? x = some z) ↔ ∃ a b h, value? x.hi = some a ∧
      value? x.lo = some b ∧ |b| ≤ |a| ∧ value? (x.hi + x.lo) = some h := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha, hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨b, hb, hz⟩ := Option.bind_eq_some_iff.mp hz
    split at hz
    · rename_i ho
      obtain ⟨h, hh, _⟩ := Option.bind_eq_some_iff.mp hz
      rw [high] at hh
      exact ⟨a, b, h, ha, hb, ho, hh⟩
    · contradiction
  · rintro ⟨a, b, h, ha, hb, ho, hh⟩
    obtain ⟨z, hz, _⟩ := guarded ha hb ho hh
    exact ⟨z, hz⟩

theorem tryNormalize_spec {x z : DoubleDouble} (hz : tryNormalize? x = some z) :
    x.normalize? = some z := by
  obtain ⟨_, _, _, ha, hb, ho, hs⟩ := (tryNormalize_iff x).mp ⟨z, hz⟩
  obtain ⟨_, ht, hr⟩ := guarded ha hb ho hs
  exact hr.trans (ht.symm.trans hz)

-- For the sum of two words, the second reference normalization is idempotent.
private theorem reference_value {x : DoubleDouble} {q : ℚ} (hx : x.toRat? = some q) :
    (Checked.ofRat q).value = x.normalize? := by
  have he : x.normalize? = split? q := by rw [normalize?, hx, Option.bind_some]
  change (split? q).bind normalize? = _
  rw [← he]
  cases hz : x.normalize? with
  | none => rfl
  | some z => exact (normalize_spec hz).2.2

theorem normalize_eq (x : DoubleDouble) :
    normalize x = x.toRat?.elim Checked.invalid Checked.ofRat := by
  unfold normalize
  cases hz : tryNormalize? x with
  | none => rfl
  | some z =>
    have hr := tryNormalize_spec hz
    obtain ⟨q, hq, _⟩ := Option.bind_eq_some_iff.mp hr
    have hv := (reference_value hq).trans hr
    have hf := (Checked.ofRat_exact hq hv).2.2
    change (⟨some z, Flags.empty⟩ : Result _) = _
    have eq (r : Result (Option DoubleDouble)) (v : r.value = some z) (f : r.flags = Flags.empty) :
        (⟨some z, Flags.empty⟩ : Result _) = r := by rw [← v, ← f]
    rw [hq, Option.elim_some]
    exact eq _ hv hf

theorem normalize_value (x : DoubleDouble) : (normalize x).value = x.normalize? := by
  rw [normalize_eq]
  cases hx : x.toRat? with
  | none => simp [normalize?, hx, Checked.invalid]
  | some q => exact reference_value hx

theorem normalize_spec {x z : DoubleDouble} (hz : (normalize x).value = some z) :
    z.toRat? = x.toRat? ∧ z.Normalized ∧ (normalize x).flags = Flags.empty := by
  have hr := (normalize_value x).symm.trans hz
  obtain ⟨hv, hn, _⟩ := DoubleDouble.normalize_spec hr
  obtain ⟨q, hq, _⟩ := Option.bind_eq_some_iff.mp hr
  rw [normalize_eq, hq, Option.elim_some] at hz ⊢
  exact ⟨hv.trans hq, hn, (Checked.ofRat_exact hq hz).2.2⟩

end Silmaril.Proofs.Numeric.Ieee754.DoubleDouble.Packed
