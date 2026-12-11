module

public import Compared
import Prefix
import Part0
import Part1
import Part2
import Part3
import Part4
import Part5
public import Original
meta import Lean.Util.CollectAxioms

/-! # The readback and schema proofs concern the same parsed development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open Shallow NativeFields MaybeClaims.Whole
attribute [local irreducible] prepared Standard.Prepared.rules Standard.prepare

theorem compared {ss} (parsed : Elaboration.parseSources ss = .ok AST.inputs) : view parsed = some true := by
  refine compared_of parsed (checkedPrefix parsed) ?_
  simp only [indices, List.forall_mem_cons]
  exact ⟨checkedPart0 parsed, checkedPart1 parsed, checkedPart2 parsed,
    checkedPart3 parsed, checkedPart4 parsed, checkedPart5 parsed, by simp⟩

theorem inspected : inspect (linked target selected) :=
  success_view (result target selected)
    (fun b => inspect ⟨plan target selected, AST.inputs, files.property, b⟩) (compared files.property)

attribute [local irreducible] linked

/-- No closed assertion, non-ground schema or earlier occurrence is skipped. -/
theorem discharged :
    let b := (linked target selected).development
    ∀ q ∈ b.obligations, q.sentence.holds (Development.runtime b.world) :=
  obligations_hold _ (ground _ inspected) (all_schemas target selected)

/-- Validity in the institution of the selected, pinned source runtime. -/
theorem valid :
    let b := (linked target selected).development
    ∀ q ∈ b.obligations, (Development.plain.room (Development.adapted b)).Entails ∅ q.sentence :=
  fun q h => (Development.adapted_sentence _ _).mpr (discharged q h)

run_elab do
  for thm in [``replay, ``inventory, ``inspected, ``observations, ``discharged, ``valid] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
