module

import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Thms
import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Library.Numbers.Emitted.Defs
import all Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Defs
import all Init.Data.Repr
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open Standard.VerifiedTargets.Emitted
open scoped Shallow
set_option maxRecDepth 8192

private def rawFields (c : Claim) :=
  ["hol","open","lem_numAuxiliary",c.label] ++ typeFields openTy ++ bodyFields (Native.table false) (Native.raw c).erase

private def raw (c : Claim) : Hol.Raw c :=
  ⟨rawFields c,by cases c <;> lem_rfl,by cases c <;> lem_rfl⟩

private def wrong : Row := ⟨.discrete,["hol","claim","lem_numAuxiliary","wrong","bool","app","app",
  "const","min","=","arr","nat","arr","nat","bool","const","num","0","nat",
  "app","const","num","SUC","arr","nat","nat","const","num","0","nat"]⟩

private def negative := (Hol.resolve? wrong .bool).get (by lem_rfl)

private theorem no : wrong.value? false .bool = some false :=
  Row.truth (by lem_rfl)

/-- The same model rejects 0 = 1 and both open closures, while
validating both projections and an arbitrary certified batch. -/
theorem rejects (cs : List Hol.Certified) :
    ∃ m, Hol.Satisfied cs (raw .negative) (raw .reduced) m ∧
      ¬ (HOL4.kernelRoom _).Sat (.mk (Hol.kernel m)) negative.lower.lower := by
  obtain ⟨m,h⟩ := Hol.joint cs (raw .negative) (raw .reduced)
  exact ⟨m,h,fun yes => Bool.noConfusion (Option.some.inj (no.symm.trans ((negative.iff (h.1.aligned _)).mp yes)))⟩

/-- An accepted batch containing this false row must identify a false
claim in its original source world. -/
example {ss ps} {d : Standard.Linked .hol ss} {b}
    (ok : check d b ps) (hit : wrong ∈ ps) :
    ∃ k ∈ Batch.keys d Batch.numerical, ∃ q : Shallow.NamedClaim d.development k,
      original q.claim = false := by
  obtain ⟨k,hk,q,_,v⟩ := check_named ok hit
  exact ⟨k,hk,q,Option.some.inj (v.symm.trans no)⟩

example : (Hol.resolve? ⟨.projection,rawFields .negative⟩ .bool).isNone := by lem_rfl

example : (Hol.resolve? {wrong with fields := wrong.fields.set 18 "other"} .bool).isNone := by lem_rfl

example : value? true ["Num","num.One"] N = some (0 : Nat) := by lem_rfl

example : value? true ["Num","numeral_class.numeral"] (N.arr Reals.R) =
    some (fun n : Nat => (Arithmetic.fromDigit n : ℝ)) := by lem_rfl

example : Rational.divide Standard.holNumbers (3 : Rat) ≠ Rational.divide Standard.holNumbers (0 : Rat) :=
  fun e => (by decide : (3 : Rat) ≠ 0) ((common_inverse _).mp e)

/-- These profiles cannot share their entire integer square root function. -/
example : ¬ ∃ f : Int → Int, Operation.integerRoot.Law false f ∧ Operation.integerRoot.Law true f := by
  rintro ⟨f,a,b⟩
  exact (by decide +kernel : Reals.integerRoot false (-1) ≠ Reals.integerRoot true (-1))
    ((a _).symm.trans (b _))

run_elab do
  for n in [``Row.exact, ``Row.value_eq, ``Compared.origin, ``common_inverse, ``hol_fraction_all, ``realPower_eq,
      ``rationalPower_eq, ``realFraction_eq, ``integerRoot_eq, ``Source.Shape.recover,
      ``check_ordered, ``check_named, ``check_projection,
      ``Hol.shared_sources, ``Slots.shared_sources, ``Hol.Raw.instantiated,
      ``rationalFraction_eq, ``Slots.slot_iff, ``Slots.source_iff, ``Slots.consistent, ``Slots.ofEquations,
      ``Slots.complete, ``Hol.Resolved.source_iff, ``Hol.aligned_iff, ``Hol.Raw.iff, ``Hol.complete, ``rejects] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
