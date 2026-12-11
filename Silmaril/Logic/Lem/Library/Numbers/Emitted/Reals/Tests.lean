module

import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Thms
meta import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Standard.VerifiedTargets.Emitted

example : ⌊root false (Int.cast (-5) : ℝ)⌋ = 0 := by
  rw [integerRoot_eq]; decide +kernel

example : ⌊root true (Int.cast (-5) : ℝ)⌋ = -3 := by
  rw [integerRoot_eq]; decide +kernel

-- A non-integral radicand or an unobserved input has no floor certificate here.
#guard sqrt? true (some (.rat (1/2))) == none && sqrt? false none == none
#guard (Exact.asRat (some (.sqrt false 5))).isNone

-- The exponent is signed. A missing base is still unknown, even at zero.
#guard
  let pow : Option Exact → Option Int → Option Exact := Symbol.zpow.image false
  pow (some (.rat (-2))) (some (-3)) == some (.rat (-1/8)) &&
    pow (some (.rat 0)) (some (-1)) == some (.rat 0) &&
    pow (some (.rat 0)) (some 0) == some (.rat 1) && (pow none (some 0)).isNone

-- Both comparisons decode. One is false, and the normalized predicates differ.
#guard
  let hd := ["isabelle","claim","Lem_numAuxiliary","same"]
  let one := ["const","Groups","one_class.one","real"]
  let readCmp := fun op =>
    let xs := hd ++ ["bool","app","app","const","Orderings",op,"arr","real","arr","real","bool"] ++ one ++ one
    (read (table true) hd .bool xs).bind (predicate? true)
  readCmp "ord_class.less" == some (.cmp true 1 1) &&
    readCmp "ord_class.less_eq" == some (.cmp false 1 1) && (readCmp "ord_class.greater").isNone

run_elab do
  for n in [``Binding.eq, ``Prim.valid, ``inspect_valid, ``inspectSource, ``sourcePredicate?,
      ``power?, ``Site.solution, ``Power.eq, ``Power.native_eq, ``Power.inputs, ``native_valid, ``observe?, ``Observation.observed, ``Observation.hol4_iff, ``Observation.isabelle_iff] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
