module

public import Silmaril.Numeric.Approx.Integer.Posit.Defs
public import Silmaril.Numeric.Approx.Integer.Thms
public import Silmaril.Numeric.Unum.TypeIII.Thms
import Silmaril.Proofs.Numeric.Approx.Integer.Posit.Image

/-! Integer exactness for posits with two exponent bits (2022 standard). -/

public section

namespace Silmaril.Numeric.Approx

open Unum.TypeIII

variable {n : ℕ}

theorem posit_checked (h : 2 ≤ n) (z : ℤ) :
    checkedPositInt h z ≠ none ↔ ExactInt (Posit n) z :=
  Proofs.Numeric.Approx.Integer.posit_checked h z

theorem posit_checked_roundTrips (h : 2 ≤ n) {z : ℤ} (hz : checkedPositInt h z ≠ none) :
    RoundTrips (checkedPositInt h) z :=
  Proofs.Numeric.Approx.Integer.posit_checked_roundTrips h hz

theorem posit_checked_collisionFree (h : 2 ≤ n) (z : ℤ) :
    CollisionFree (checkedPositInt h) z ↔ ExactInt (Posit n) z :=
  (checked_collisionFree (fun _ => posit_checked_roundTrips h) z).trans (posit_checked h z)

theorem posit_roundTrips (h : 2 ≤ n) (z : ℤ) :
    RoundTrips (positInt h) z ↔ ExactInt (Posit n) z :=
  Proofs.Numeric.Approx.Integer.posit_roundTrips h z

theorem posit_exactInt_neg (z : ℤ) : ExactInt (Posit n) (-z) ↔ ExactInt (Posit n) z :=
  Proofs.Numeric.Approx.Integer.posit_exactInt_neg z

/-- A bound on the whole integer image, including sparse values. -/
theorem posit_exactInt_bound {z : ℤ} (hz : ExactInt (Posit n) z) :
    |(z : ℚ)| ≤ (2 : ℚ) ^ (4 * ((n : ℤ) - 2)) :=
  Proofs.Numeric.Approx.Integer.posit_exactInt_bound hz

theorem posit8_exactIntRange : ExactIntRange (Posit 8) 16 16 :=
  Proofs.Numeric.Approx.Integer.posit8_exactIntRange

end Silmaril.Numeric.Approx
