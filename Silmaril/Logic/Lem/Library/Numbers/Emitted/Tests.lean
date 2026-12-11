module

import Silmaril.Logic.Lem.Library.Numbers.Emitted.Discrete
meta import Silmaril.Logic.Lem.Library.Numbers.Emitted.Discrete
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted
open Native Standard.VerifiedTargets.Emitted

example : readType 2 ["arr","word32","word64"] =
    some (Core.Ty.arr FixedTypes.int32 FixedTypes.int64, []) := by decide +kernel

example : readType 3 ["word16"] = none := by decide +kernel

private def rawFields (c : Claim) :=
  ["hol", "open", "lem_numAuxiliary", c.label] ++ typeFields openTy ++ bodyFields (table false) (raw c).erase

/- Exercise the signed literals and the indices beneath three binders. -/
#guard [Claim.negative, .reduced].all fun c =>
  let row := rawFields c
  let check := fun xs => (exact? (raw c) (readOpen c xs)).isSome
  check row && !check (row.map fun s => if s == "BIT2" then "BIT1" else s) &&
  !check (row.map fun s => if s == "2" then "1" else s) &&
  !check (row.map fun s => if s == "rat_div" then "rat_mul" else s) &&
  !check (row.map fun s => if s == "integer" then "other" else s) &&
  !check (row.set 1 "claim") && !check (row ++ ["true"])

example (z : Rat) :
    letI := Native.D
    (raw .negative).value (model false z) Fin.elim0 Rat.num denominator = true := by
  rw [raw_eq]; exact intended _ _

example (z : Rat) :
    letI := Native.D
    (raw .reduced).value (model false z) Fin.elim0 (fun _ => (0 : Int)) (fun _ => (1 : Int)) = false := by
  rw [raw_eq]; exact counterexample _ _

-- Interpret a false comparison, and reject a correct constant at the wrong instance.
#guard
  let I := Arithmetic.table true
  let x := ["const", "Groups", "one_class.one", "int"]
  let row := ["isabelle", "claim", "Lem_numAuxiliary", "strict", "bool", "app", "app",
    "const", "Orderings", "ord_class.less", "arr", "int", "arr", "int", "bool"] ++ x ++ x
  I.truth? Arithmetic.model row == some false &&
    (I.truth? Arithmetic.model (row.set 13 "nat")).isNone &&
    (I.truth? Arithmetic.model (row.set 8 "Groups")).isNone

run_elab do
  for name in [``paired?, ``openPair?, ``Paired.observed, ``OpenPair.function_eq, ``OpenPair.intended,
      ``Paired.hol4_iff, ``Paired.isabelle_iff, ``Native.hol4_raw, ``OpenPair.discrepancy, ``Native.criterion, ``Native.signed_eq, ``Source.Equality.iff,
      ``Source.Reconstruction.projection_eq, ``Source.Reconstruction.constructor_eq,
      ``Arithmetic.observe?, ``Arithmetic.Matched.iff, ``Arithmetic.Dictionary.selected,
      ``Arithmetic.Observation.observed, ``Arithmetic.Observation.hol4_iff, ``Arithmetic.Observation.isabelle_iff] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Library.Numbers.Emitted
