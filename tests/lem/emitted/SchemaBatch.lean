module

public import Consumers
public import SchemaFields
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas.Thms
import all Init.Data.Repr
meta import Lean.Util.CollectAxioms

/-! # Linking the four kernel propositions to the same whole-source development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open NativeFields Shallow Options.Schemas MaybeClaims.Whole
open scoped Shallow
attribute [local irreducible] linked prepared
noncomputable section

set_option maxRecDepth 16384

theorem schemaFields : schemas = Law.all.map (Law.fields isabelleProfile) := by lem_rfl

def schemaKey (l : Law) := ["Maybe", l.label]

theorem schemaKeys : Law.all.map schemaKey = MaybeClaims.Whole.keys := rfl

theorem schema_mem (l : Law) : schemaKey l ∈ MaybeClaims.Whole.keys := by
  rw [← schemaKeys]; exact List.mem_map_of_mem (by cases l <;> decide)

def sourceGoal (l : Law) := goal target selected (schemaKey l) (schema_mem l)
def schemaModel := interpretation rfl optionInputs.valid

/-- Uniqueness of the allocated group identifies both carrier
interpretations, including the Boolean instance used by Paired.joint. -/
theorem schemaModel_eq : schemaModel = interpretation (shape target selected) (law target selected) :=
  interpretation_of_inputs client (plan target selected) (by unfold client linked; rfl)
    (family target selected) (List.getElem_mem _) _ (header target selected)
    (shape target selected) (law target selected) optionInputs (observations client inspected).2.2.2.choose_spec.1

theorem schemaLookup (l : Law) :
    proposition? client.development (schemaKey l) = some (l.source (shape target selected) (law target selected)) := by
  rw [lookup target selected _ (schema_mem l)]
  cases l <;> rfl

theorem schema_iff (l : Law) :
    (l.sentence isabelleProfile).holds schemaModel ↔ (sourceGoal l).Holds := by
  rw [schemaModel_eq]; exact (comparison _ _ _ l).trans (iff_of_eq ((sourceGoal l).holds_eq (schemaLookup l)).symm)

open HOL4.FromLem in
/-- Satisfaction for every type assignment in the selected target
family. HOL4 can use any fresh vocabulary. -/
def targetHolds (isa : Bool) (l : Law) : Prop :=
  if isa then (ToIsabelle.translate (l.sentence true)).holds (ToIsabelle.expand schemaModel)
  else ∀ V, Family.family.holds schemaModel (Family.sentence V (l.sentence false))

private theorem target_iff (isa : Bool) (l : Law) :
    targetHolds isa l ↔ (l.sentence isa).holds schemaModel := by
  cases isa
  · exact ⟨fun H => (HOL4.FromLem.Family.sat_iff ..).mp (H HOL4.FromLem.Family.supply),
      fun H _ => (HOL4.FromLem.Family.sat_iff ..).mpr H⟩
  · simp only [targetHolds, ↓reduceIte, ToIsabelle.satisfaction, ToIsabelle.restrict_expand]

/-- Comparison and discharge for any of the four named source obligations. -/
theorem law_iff (l : Law) : targetHolds isabelleProfile l ↔ (sourceGoal l).Holds :=
  (target_iff isabelleProfile l).trans (schema_iff l)

theorem law_sat (l : Law) : targetHolds isabelleProfile l :=
  (law_iff l).mpr (named _ _ _ (schema_mem l))

/-- A typed proposition for every actual readback. Its target
satisfaction is equivalent to the named source obligation, which
the independent source proof discharges. -/
theorem schemas_sat : ∀ xs ∈ schemas, ∃ l : Law, xs = l.fields isabelleProfile ∧
    (targetHolds isabelleProfile l ↔ (sourceGoal l).Holds) ∧ targetHolds isabelleProfile l := by
  rw [schemaFields]
  intro xs hit
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hit
  exact ⟨l, rfl, law_iff l, law_sat l⟩

private def changed (a b : String) :=
  schemas.map (fun row => row.map (fun x => if x == a then b else x))

-- The result type on the right clause of map and bind is independent.
private theorem rejectsTiedTypes :
    (changed "3" "1" == Law.all.map (Law.fields isabelleProfile)) = false := by lem_rfl

-- Keep the full types but replace the imported option function.
private theorem rejectsOtherName :
    (changed (if isabelleProfile then "bind" else "OPTION_BIND") "other" ==
      Law.all.map (Law.fields isabelleProfile)) = false := by lem_rfl

private theorem rejectsOtherProfile :
    (schemas == Law.all.map (Law.fields (!isabelleProfile))) = false := by lem_rfl

run_elab do
  for thm in [``schemaFields, ``schemaKeys, ``schemaModel_eq, ``schemaLookup, ``schema_iff, ``schemas_sat,
      ``rejectsTiedTypes, ``rejectsOtherName, ``rejectsOtherProfile] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
