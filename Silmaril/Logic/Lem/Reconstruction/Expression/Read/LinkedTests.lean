module

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Linked
import Silmaril.Logic.Lem.Shallow.Examples
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Reading a polymorphic Lem definition through a module alias -/

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.LinkedTests
open Core Elaboration Shallow.Examples
open scoped Shallow

private def sig : Elaboration.Signature := ⟨["a", "b", "c"], combScheme.body⟩
private def checkComb := ordinaryDefinition? project.development ["Client", "F", "comb"] sig 12
private def imported := checkComb.get (by lem_rfl)

example : imported.value.key = ["Function", "comb"] := by lem_rfl
example : imported.rhs.span.start.file = "function.lem" := by lem_rfl
example : Job.definition imported.value.key imported.ns imported.spec imported.rhs ∈ project.development.files.jobs :=
  imported.job

-- Same scheme, wrong declaration parameter names.
private def renamed : Elaboration.Signature := ⟨["c", "b", "a"], combScheme.body⟩
example : (ordinaryDefinition? project.development ["Client", "F", "comb"] renamed 12).isSome = false := by lem_rfl
example : (ordinaryDefinition? project.development ["comb"] sig 12).isSome = false := by lem_rfl

-- An inferred, monomorphic definition has no explicit signature.
example : (ordinaryDefinition? project.development ["Client", "neg"] ⟨[], .arr .bool .bool⟩ 4).isSome := by lem_rfl

run_cmd do
  for n in [``definition?, ``Definition.denotes, ``imported] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.LinkedTests
