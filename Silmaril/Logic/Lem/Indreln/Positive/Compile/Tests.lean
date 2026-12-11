module

import Silmaril.Logic.Lem.Indreln.Positive.Compile.Targets
import Silmaril.Logic.Lem.Indreln.Examples.Thms
meta import Lean.Util.CollectAxioms

/-! # Simultaneous predicates at every input in the induced HOL4 model -/

namespace Silmaril.Logic.Lem.Indreln.Positive.Compile.Tests
open Core Binders
open HOL4.FromLem

private theorem parity {T : TypeModel} (v : Family.Vocabulary 0) (i : Fin 2) (x : Nat) :
    let M := Indreln.Compile.model (@Data.model T)
    let B := Examples.parity
    Family.read v (declaration (B.rules.map ofRule) i) (B.names i) (Indreln.Compile.model M) Fin.elim0 x =
      true ↔ x % 2 = i.val := by
  dsimp only
  rw [Family.read_eq, value_eq _ _ _ (monotone_ofRule _ _ Examples.parity), denotes_ofRule]
  let X := Examples.parity.denotes (@Data.model T) Fin.elim0
  exact (Set.ext_iff.mp (congrFun (relations_characteristic X) i) (fun _ => x)).trans (Examples.parity_iff i x)

run_elab do
  for name in [``definitions_model, ``definitions_ofRule, ``hol_eval_iff, ``hol4_equation,
      ``hol4_value, ``isabelle_value, ``parity] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Positive.Compile.Tests
