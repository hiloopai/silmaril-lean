module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Thms
import all Init.Data.Repr
meta import Lean.Util.CollectAxioms

/-! # Independent type arguments and native operation identities -/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas
open scoped Shallow

example (isa) : Law.all.map (fun l => (l.sentence isa).params) = [3, 2, 4, 4] := rfl

-- No bound term variable has index 3 in these two claims. Replacing
-- type parameter 3 by 1 would tie the result types of the two clauses.
private theorem independent :
    [false, true].all fun isa => [Law.map, Law.bind].all fun l =>
      let row := l.fields isa
      row.map (fun x => if x == "3" then "1" else x) != row := by lem_rfl

private theorem equality_instances :
    key true Sym.eq = ["HOL", "eq"] ∧
      typeFieldsAt (Core.Ty.arr (.param 0) (.arr (.param 0) .bool) : Core.Ty 1) =
        ["arr", "param", "0", "arr", "param", "0", "bool"] ∧
      readType 3 ["param", "0"] = none := by exact ⟨rfl, by lem_rfl, rfl⟩

private def wrongTag : Claim 1 :=
  every (.param 0) (eq (present (.var 0)) (absent (.param 0)))

/-- A well-typed substitution of the wrong constructor is false
at every assignment, including singleton payloads. -/
private theorem rejects_tag {D : Core.TypeModel} (c : Coordinates D) (δ : Core.TyEnv 1) :
    wrongTag.value (model c) δ = false := by
  change Shallow.MaybeClaims.allT (fun x =>
    equal (Shallow.MaybeClaims.opt D (δ 0)) (c (δ 0) (some x)) (c (δ 0) none)) = false
  have : Nonempty (δ 0).carrier := ⟨(δ 0).point⟩
  simp [Shallow.MaybeClaims.allT, equal]

run_elab do
  for decl in [``absent_eq, ``present_eq, ``elim_eq, ``map_eq, ``bind_eq, ``comparison, ``hol4_iff, ``isabelle_iff,
      ``inputs_unique, ``coordinates_bit, ``interpretation_of_inputs, ``import_agrees, ``both_agrees,
      ``typed_key_injective, ``agrees_of_key, ``hol4_overlap, ``isabelle_overlap,
      ``independent, ``equality_instances, ``rejects_tag] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {decl}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas
