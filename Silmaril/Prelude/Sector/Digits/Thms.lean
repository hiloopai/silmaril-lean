module

public import Silmaril.Prelude.Sector.Digits.Defs
public import Silmaril.Prelude.Bytes.Digits.Thms
import Silmaril.Proofs.Prelude.Sector.Digits

/-! # Base-256 digits: theorems

Read-after-write laws for `digit`/`setDigit`, the bound `setDigit` keeps, and the facts relating
digits to `KBytes.unpack`/`KBytes.leVal` (indexing, splitting, bounds). Proofs are in
`Silmaril.Proofs.Prelude.Sector.Digits`.
-/

@[expose] public section

namespace Silmaril.Base256

open Silmaril.KBytes

theorem setDigit_lt {v k i : Nat} (hv : v < 256 ^ k) (hi : i < k) (b : UInt8) :
    setDigit v i b < 256 ^ k :=
  Proofs.Prelude.Sector.Digits.setDigit_lt hv hi b

@[simp] theorem digit_setDigit_self (v i : Nat) (b : UInt8) : digit (setDigit v i b) i = b :=
  Proofs.Prelude.Sector.Digits.digit_setDigit_self v i b

theorem digit_setDigit_of_ne (v : Nat) {i j : Nat} (h : i ≠ j) (b : UInt8) :
    digit (setDigit v i b) j = digit v j :=
  Proofs.Prelude.Sector.Digits.digit_setDigit_of_ne v h b

/-- Position `j` of the `k` low digits is digit `j`. -/
theorem getElem_unpack (k v j : Nat) (h : j < (unpack k v).length) :
    (unpack k v)[j] = digit v j :=
  Proofs.Prelude.Sector.Digits.getElem_unpack k v j h

theorem getElem?_unpack (k v j : Nat) (h : j < k) : (unpack k v)[j]? = some (digit v j) :=
  Proofs.Prelude.Sector.Digits.getElem?_unpack k v j h

/-- Writing a digit is `List.set` on the digit list. -/
theorem unpack_setDigit (k v i : Nat) (b : UInt8) :
    unpack k (setDigit v i b) = (unpack k v).set i b :=
  Proofs.Prelude.Sector.Digits.unpack_setDigit k v i b

/-- The little-endian value of `n` bytes is below `256 ^ n`. -/
theorem leVal_lt (bs : List UInt8) : leVal bs < 256 ^ bs.length :=
  Proofs.Prelude.Sector.Digits.leVal_lt bs

theorem unpack_mod_pow (k v : Nat) : unpack k (v % 256 ^ k) = unpack k v :=
  Proofs.Prelude.Sector.Digits.unpack_mod_pow k v

theorem unpack_add (a b v : Nat) : unpack (a + b) v = unpack a v ++ unpack b (v / 256 ^ a) :=
  Proofs.Prelude.Sector.Digits.unpack_add a b v

end Silmaril.Base256
