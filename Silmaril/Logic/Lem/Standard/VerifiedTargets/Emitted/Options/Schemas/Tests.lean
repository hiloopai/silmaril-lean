module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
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

run_elab do
  for decl in [``absent_eq, ``present_eq, ``elim_eq, ``map_eq, ``bind_eq, ``comparison, ``hol4_iff, ``isabelle_iff,
      ``inputs_unique, ``coordinates_bit, ``interpretation_of_inputs, ``import_agrees, ``both_agrees,
      ``independent, ``equality_instances] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {decl}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas
