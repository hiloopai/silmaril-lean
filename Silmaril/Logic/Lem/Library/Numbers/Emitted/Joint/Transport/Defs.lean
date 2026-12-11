module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Thms

/-! # The equations of the two provers' rational projections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Coordinates

/-- HOL4's RATD_NZERO, gcd_RATND and RATN_DIV_RATD.
The denominator is natural. Division may use any reciprocal at zero. -/
def hol (z : Rat) (n : Rat → Int) (b : Rat → Nat) : Prop :=
  ∀ x, b x ≠ 0 ∧ (n x).natAbs.Coprime (b x) ∧
    Rational.divide Standard.holNumbers z (Rat.ofInt (n x)) (Rat.ofInt (Int.ofNat (b x))) = x

/-- Isabelle's quotient_of_denom_pos, quotient_of_coprime and Fract_quotient_of. -/
def isabelle (p : Rat → Int × Int) : Prop :=
  ∀ x, 0 < (p x).2 ∧ (p x).1.natAbs.Coprime (p x).2.natAbs ∧ Rat.divInt (p x).1 (p x).2 = x

abbrev num := (Native.ref .num).map (projection false)
abbrev den := (Native.ref .den).map (projection false)
abbrev pair := (Native.ref .quotient).map (projection true)

/-- The named Num values as installed in the source world. -/
def installed {t ss} {d : Standard.Linked t ss} (L : Source.Entries d) (x : Rat) : Int × Int :=
  (Source.eval d (Source.use L .num) x, Source.eval d (Source.use L .den) x)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Coordinates

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol
open Core

/-- Only the instances in these terms, including both open readings. -/
def used (cs : List Certified) (x : Raw .negative) (y : Raw .reduced) : List (Ref F 0) :=
  Lem.ToHOL.refs x.term.term ++ Lem.ToHOL.refs y.term.term ++ cs.flatMap fun c => Lem.ToHOL.refs c.read.term

def Compatible (rs : List (Ref F 0)) (P : HOL4.Signature O) (m : Meaning) : Prop :=
  ∀ r ∈ rs, ∀ s (a : Declaration r s), a.const.visible P → Equations false r (a.pull m)

/-- Agreement on exactly the instances in the readings. Unused declarations
of the parent may have other interpretations. -/
def SatisfiedOn (cs : List Certified) (x : Raw .negative) (y : Raw .reduced) (m : Meaning) : Prop :=
  Aligned m (used cs x y) ∧ x.Distinguished m ∧ y.Distinguished m ∧
    ∀ z ∈ cs, (HOL4.kernelRoom O).Sat (.mk (kernel m)) z.read.lower.lower

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Hol
