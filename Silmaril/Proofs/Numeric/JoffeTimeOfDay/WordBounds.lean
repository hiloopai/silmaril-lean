module

import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeTimeOfDay

theorem wholeProductsFit {t : Nat} (ht : t < 2^32) :
    t * 1193047 < 2^63 ∧ t * 71582789 < 2^63 ∧ t * 4026531799 < 2^64 := by
  omega

theorem wideProductFits {x multiplier : Nat} (hx : x < 2^64) (hm : multiplier < 2^64) :
    x * multiplier < 2^128 :=
  show x * multiplier < 2^64 * 2^64 from Nat.mul_lt_mul'' hx hm

theorem ms2ProductsFit {t : Nat} (ht : t < 2^32) :
    t * 274877907 < 2^64 ∧ t * 1172812403 < 2^64 ∧ t * 2501999793 < 2^64 := by
  omega

theorem ns5ProductsFit {t : Nat} (ht : t < 86400000000000) :
    let x := t / 2^9
    x * 99881871 < 2^64 ∧ x * 2199 + x * 99881871 / 2^32 < 2^64 := by
  dsimp only
  omega

theorem ns6ProductsFit {t : Nat} (ht : t < 86400000000000) :
    let x := t / 2^9
    x * 39 < 2^64 ∧ x * 36028797 + x * 39 / 2^11 < 2^64 := by
  dsimp only
  omega

end Silmaril.Proofs.Numeric.JoffeTimeOfDay
