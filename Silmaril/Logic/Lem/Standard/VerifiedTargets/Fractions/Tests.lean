module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions.Thms
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions.Defs

/-! # Executable Standard link of the fraction declarations and kernel boundary cases -/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions

open Library.Numbers
open Rational.Examples

/-- Run the *combined* policy on the same parse. This checks the
selected identity and concrete values. The general theorems use the
numeric link with explicit inverse choices. -/
private def probe (t : Surface.Target) : Bool := Id.run do
  let .ok ⟨p, b⟩ := linkFiles t source.val | return false
  let some x := Shallow.value? b key scheme | return false
  let lift : Core.TypeModel → Type := fun D => @Core.Val _ D Fin.elim0 scheme.body
  let f : Int → Int → Rat := cast (congrArg lift p.rationals.eq_types.symm) (x.apply Fin.elim0)
  return x.key == key && retainSites (b.files.jobs.filter foreignSite) x.key &&
    f 6 (-3) == -2 && f 1 0 == 0 && f 5 0 == 0

#guard probe .hol
#guard probe .isabelle

example : fraction holNumbers (0 : Rat) 1 0 ≠ Rational.holCons 3 1 0 :=
  fun h => by simpa using (pinned_iff 3 1 0).mp h

example : fraction (.hol id id) (3 : Rat) 1 0 = Rational.holCons 3 1 0 :=
  (hol_printer_iff id id 3 1 0).mpr (.inr (.inr rfl))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions
