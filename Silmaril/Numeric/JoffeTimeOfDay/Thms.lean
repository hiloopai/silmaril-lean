module

public import Silmaril.Numeric.JoffeTimeOfDay.Defs
public import Silmaril.Numeric.UnixRepresentation.Thms
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Arithmetic
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Nominal
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Neri
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.WholeSeconds
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Leap
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Milliseconds
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Nanoseconds
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Consroe
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.WordBounds

public section

namespace Silmaril.Numeric.JoffeTimeOfDay

/-- Ordinary clock fields have the nominal one-day bounds. -/
theorem elapsed_bounds {t : Nat} (ht : t < 86400) :
    (elapsed t).hour < 24 ∧ (elapsed t).minute < 60 ∧ (elapsed t).second < 60 :=
  Proofs.Numeric.JoffeTimeOfDay.elapsed_bounds ht

/-- The normalized whole-second offset gives the existing nominal clock fields. -/
theorem elapsed_eq_ofTimespec {kind : Timestamp.Kind} (value : UnixRepresentation.Timespec kind) :
    let fields := UnixRepresentation.CivilTime.ofTimespec value
    elapsed (value.seconds % 86400).toNat = ⟨fields.hour, fields.minute, fields.second⟩ :=
  Proofs.Numeric.JoffeTimeOfDay.elapsed_eq_ofTimespec value

/-! The equalities below concern elapsed durations. The unbounded traditional
equalities specialize to the full UInt32 input domain of the C++ routines. -/

theorem traditional1_eq (t : Nat) : traditional1 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.traditional1_eq t

theorem traditional2_eq (t : Nat) : traditional2 t = elapsed t := rfl

theorem traditional3_eq (t : Nat) : traditional3 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.traditional3_eq t

/-- The upper bound is dictated by the hour reciprocal in the pinned code. -/
theorem traditional1FP_eq {t : Nat} (ht : t ≤ 2257198) : traditional1FP t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.traditional1FP_eq ht

theorem neri_eq {t : Nat} (ht : t ≤ 97612918) : neri t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.neri_eq ht

theorem neriFP_eq {t : Nat} (ht : t ≤ 97612918) : neriFP t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.neriFP_eq ht

theorem neriOriginal_eq {t : Nat} (ht : t ≤ 2257198) : neriOriginal t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.neriOriginal_eq ht

theorem v1_eq (t : Nat) : v1 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.subtractFields_eq t

theorem v1FP_eq {t : Nat} (ht : t ≤ 2257198) : v1FP t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.v1FP_eq ht

theorem v2_eq {t : Nat} (ht : t ≤ 2255818) : v2 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.v2_eq ht

theorem v2Wide_eq {t : Nat} (ht : t ≤ 2255818) : v2Wide t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.v2Wide_eq ht

theorem v3_eq {t : Nat} (ht : t ≤ 2257198) : v3 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.v3_eq ht

theorem v3b_eq {t : Nat} (ht : t ≤ 2255818) : v3b t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.v3b_eq ht

theorem v3c_eq {t : Nat} (ht : t ≤ 2257198) : v3c t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.v3c_eq ht

theorem v3Wide_eq {t : Nat} (ht : t ≤ 2257198) : v3Wide t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.v3Wide_eq ht

theorem v3WideB_eq {t : Nat} (ht : t ≤ 2257198) : v3WideB t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.v3WideB_eq ht

theorem v4_eq {t : Nat} (ht : t ≤ 115199) : v4 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.v4_eq ht

/-! The local extension has a distinct constructor at the extra second. -/

theorem localLabel_nominal {t : Nat} (ht : t < 86400) :
    localLabel t = some (.nominal (elapsed t)) := by simp [localLabel, ht]

theorem localLabel_extra : localLabel 86400 = some .extraSecond := by decide

theorem localLabel_outside {t : Nat} (ht : 86400 < t) : localLabel t = none := by
  simp [localLabel, Nat.not_lt_of_ge (Nat.le_of_lt ht), Nat.ne_of_gt ht]

theorem leap0_eq {t : Nat} (ht : t ≤ 86400) :
    (localLabel t).map LocalLabel.fields = some (leap0 t) :=
  Proofs.Numeric.JoffeTimeOfDay.leap0_eq ht

theorem leap1_eq {t : Nat} (ht : t ≤ 86400) :
    (localLabel t).map LocalLabel.fields = some (leap1 t) :=
  Proofs.Numeric.JoffeTimeOfDay.leap1_eq ht

theorem leap2_eq {t : Nat} (ht : t ≤ 86400) :
    (localLabel t).map LocalLabel.fields = some (leap2 t) :=
  Proofs.Numeric.JoffeTimeOfDay.leap2_eq ht

theorem ms1_eq {t : Nat} (ht : t < 2257199000) : ms1 t = elapsedSubsecond 1000 t :=
  Proofs.Numeric.JoffeTimeOfDay.ms1_eq ht

theorem ms2_eq {t : Nat} (ht : t < 2^32) : ms2 t = elapsedSubsecond 1000 t :=
  Proofs.Numeric.JoffeTimeOfDay.ms2_eq ht

theorem ns1_eq {t : Nat} (ht : t < 2255819000000000) : ns1 t = elapsedSubsecond 1000000000 t :=
  Proofs.Numeric.JoffeTimeOfDay.ns1_eq ht

/-- UInt32 narrowing and subtraction preserve the components for the full UInt64 word. -/
theorem ns2_eq {t : Nat} (ht : t < 2^64) : ns2 t = elapsedSubsecond 1000000000 t :=
  Proofs.Numeric.JoffeTimeOfDay.ns2_eq ht

theorem ns3_eq {t : Nat} (ht : t < 86400000000000) : ns3 t = elapsedSubsecond 1000000000 t :=
  Proofs.Numeric.JoffeTimeOfDay.ns3_eq ht

theorem ns4_eq {t : Nat} (ht : t < 86400000000000) : ns4 t = elapsedSubsecond 1000000000 t :=
  Proofs.Numeric.JoffeTimeOfDay.ns4_eq ht

theorem ns5_eq {t : Nat} (ht : t < 86400000000000) : ns5 t = elapsedSubsecond 1000000000 t :=
  Proofs.Numeric.JoffeTimeOfDay.ns5_eq ht

theorem ns6_eq {t : Nat} (ht : t < 86400000000000) : ns6 t = elapsedSubsecond 1000000000 t :=
  Proofs.Numeric.JoffeTimeOfDay.ns6_eq ht

/-- Project the source's wrapped UInt64 subtraction onto the UInt32 output. -/
theorem nanoResidue_word_eq (t seconds : Nat) :
    ((t % 2^64 + 2^64 - (seconds * 1000000000) % 2^32) % 2^64) % 2^32 =
      nanoResidue t seconds :=
  Proofs.Numeric.JoffeTimeOfDay.nanoResidue_word_eq t seconds

theorem consroe1_eq {t : Nat} (ht : t ≤ 1198378) : consroe1 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.consroe1_eq ht

theorem consroe2_eq {t : Nat} (ht : t ≤ 41288398) : consroe2 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.consroe2_eq ht

theorem consroeOriginal1_eq {t : Nat} (ht : t ≤ 1198378) : consroeOriginal1 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.consroeOriginal1_eq ht

theorem consroeOriginal2_eq {t : Nat} (ht : t ≤ 6100858) : consroeOriginal2 t = elapsed t :=
  Proofs.Numeric.JoffeTimeOfDay.consroeOriginal2_eq ht

/-! Width bounds for the widened products and split nanosecond reciprocals. -/

theorem wholeProductsFit {t : Nat} (ht : t < 2^32) :
    t * 1193047 < 2^63 ∧ t * 71582789 < 2^63 ∧ t * 4026531799 < 2^64 :=
  Proofs.Numeric.JoffeTimeOfDay.wholeProductsFit ht

theorem wideProductFits {x multiplier : Nat} (hx : x < 2^64) (hm : multiplier < 2^64) :
    x * multiplier < 2^128 :=
  Proofs.Numeric.JoffeTimeOfDay.wideProductFits hx hm

theorem ms2ProductsFit {t : Nat} (ht : t < 2^32) :
    t * 274877907 < 2^64 ∧ t * 1172812403 < 2^64 ∧ t * 2501999793 < 2^64 :=
  Proofs.Numeric.JoffeTimeOfDay.ms2ProductsFit ht

theorem ns5ProductsFit {t : Nat} (ht : t < 86400000000000) :
    let x := t / 2^9
    x * 99881871 < 2^64 ∧ x * 2199 + x * 99881871 / 2^32 < 2^64 :=
  Proofs.Numeric.JoffeTimeOfDay.ns5ProductsFit ht

theorem ns6ProductsFit {t : Nat} (ht : t < 86400000000000) :
    let x := t / 2^9
    x * 39 < 2^64 ∧ x * 36028797 + x * 39 / 2^11 < 2^64 :=
  Proofs.Numeric.JoffeTimeOfDay.ns6ProductsFit ht

end Silmaril.Numeric.JoffeTimeOfDay
