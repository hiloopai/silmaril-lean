module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.File
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs
meta import Lean.Util.CollectAxioms

/-! # A module alias, an ASCII spelling and distinguishable dictionaries -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
open scoped Shallow

private def client := lem_files% ["client.lem" =>
"open import Mutual
module M = Mutual
instance (Has bool) let keep b = b end
instance (C 2) let test xs = xs.[1] end
assert across : M.leftalias false false [|false;true|]
assert back : tickright false false [|false;true|]
"]

private def checked := Shallow.success (Elaboration.linkAfter hooks development client.val) (by lem_rfl)

private theorem outcomes : checked.val.claims.map Elaboration.Claim.run = [true, false] := by lem_rfl

private theorem admits (ν : Numeric.Assignment 1) : Numeric.Satisfies header.ranges ν ↔ 0 < ν 0 := by
  simp [Numeric.Satisfies, Numeric.Constraint.holds, header, plain, Core.NumExpr.eval]; omega

private theorem order : ((origin false).route 0 1).pick 0 = 1 ∧ ((origin false).route 1 0).pick 1 = 0 :=
  ⟨by lem_rfl, by lem_rfl⟩

run_cmd do
  for n in [``Row.specifies, ``Origin.pick_comp, ``Header.tables, ``Header.published, ``Origin.reading,
      ``targets_source_iff, ``Origin.unique_expansion, ``Origin.install, ``Origin.recorded, ``Origin.found,
      ``Origin.installed_generic, ``Origin.source_iff, ``linked, ``linked_targets, ``Written.issued, ``accepts, ``issued, ``common,
      ``runtime_step, ``program, ``matched, ``original, ``targets, ``loop_targets, ``loop_source, ``different_models, ``no_program, ``different,
      ``canonical, ``result_at, ``outcomes, ``admits, ``order] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
