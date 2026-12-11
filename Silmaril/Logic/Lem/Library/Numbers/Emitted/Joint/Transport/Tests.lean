module

import Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint.Transport.Rooms
import Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.Repr
meta import Lean.Util.CollectAxioms

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
open scoped Shallow
set_option maxRecDepth 8192

-- Both tests accept 8/4 at the rational 2. The native laws require 2/1.
private def n (x : Rat) : Int := if x = 2 then 8 else x.num
private def b (x : Rat) : Nat := if x = 2 then 4 else x.den
private def signed (x : Rat) := Int.ofNat (b x)

example (c : Claim) : c.test 0 n signed = true := by cases c <;> decide +kernel

example (z : Rat) : ¬ Coordinates.hol z n b := fun h =>
  (by decide +kernel : b 2 ≠ Rat.den 2) (congrFun ((Coordinates.hol_iff z n b).mp h).2 2)

example : ¬ Coordinates.isabelle (fun x => (n x,signed x)) := fun h =>
  (by decide +kernel : signed 2 ≠ denominator 2)
    (congrArg Prod.snd (congrFun ((Coordinates.isabelle_iff _).mp h) 2))

namespace Hol

example (cs : List Certified) (x : Raw .negative) (y : Raw .reduced) (m : Meaning)
    (P : HOL4.Signature O) (separate : ∀ q s, signature.lookup q = some s → P.lookup q ≠ some s) :
    ∃ a, (kernel a).restrict P = (kernel m).restrict P ∧ SatisfiedOn cs x y a :=
  (extend_joint_iff cs x y m P).mpr (fun _ _ _ decl vis => (separate _ _ decl.visible vis).elim)

private abbrev shape := Shape.arr .rat .nat

private noncomputable def supply (t : HOL.Ty (HOL4.Symbol O)) : @HOL.DenoteTy _ H.toHOL t := by
  classical
  exact if h : t = shape.ty.lower then h.symm ▸ shape.encode (fun _ : Rat => (0 : Nat))
    else @HOL.defaultValue _ H.toHOL t

@[instance_reducible] private noncomputable def zero : Meaning :=
  letI := H.toHOL
  { denote := fun _ t _ => supply t }

private theorem bad : ratD.pull zero (2 : Rat) = (0 : Nat) := by
  have empty {a : HOL4.Ty O 0} (v : HOL4.Instance O 0) (hv : v.visible signature) (e : v.type = a) :
      (e ▸ .const v hv : HOL4.Term signature [] a).closed ((kernel zero).restrict signature) =
        supply a.lower := by cases e; rfl
  unfold Declaration.pull Declaration.term
  erw [empty ratD.const ratD.visible ratD.type]
  change shape.encode.symm (supply shape.ty.lower) (2 : Rat) = (0 : Nat)
  classical
  erw [supply,dite_eq_left rfl,Equiv.symm_apply_apply]

-- A visible zero denominator cannot be changed by an extension.
example (cs : List Certified) (x : Raw .negative) (y : Raw .reduced)
    (hit : Coordinates.den ∈ used cs x y) :
    ¬ ∃ a, (kernel a).restrict signature = (kernel zero).restrict signature ∧ SatisfiedOn cs x y a := by
  intro h
  have e := (extend_joint_iff cs x y zero signature).mp h _ hit _ ratD ratD.visible
  have v := congrFun ((equations_iff _ _ _).mp e) (2 : Rat)
  exact Nat.zero_ne_one (bad.symm.trans (v.trans (by lem_rfl)))

end Hol

run_elab do
  for n in [``Coordinates.hol_iff,``Coordinates.isabelle_iff,``Coordinates.hol_source,``Coordinates.isabelle_source,
      ``Hol.projections_iff,``Hol.Raw.installed,``Hol.Raw.projected,``Slots.quotient_source,``Hol.extend_joint_iff,
      ``Hol.extend_visible_iff,``Hol.SatisfiedOn.map,``Hol.Resolved.source_map_iff,``Slots.source_map_iff] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Joint
