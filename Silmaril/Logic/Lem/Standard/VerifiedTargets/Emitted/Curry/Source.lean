module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify

/-! # Job selection and exact readbacks in one linked world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry

open Core
open Library.Basic (Op)
open scoped Shallow
variable (isa : Bool)

theorem linked : linkSources (target isa) _ (some fullPredicates) = .ok (project isa) :=
  files.standardWith_ok (by cases isa <;> decide +kernel)

theorem sites : (project isa).foreignSites.filterMap termKey? = [Op.structural.key] := by
  cases isa <;> lem_rfl

theorem keys : (curry isa).key = curryKey ∧ (test isa).key = testKey ∧ (comparison isa).key = Op.structural.key := by
  cases isa <;> decide +kernel

noncomputable def curryCert := (check isa (curried isa) (retain isa) (curryFields isa)).get
  (by cases isa <;> decide +kernel)
noncomputable def distinctCert := (check isa (curried isa distinctArgs) (retain isa)
  (curryFields isa (σ := distinctArgs))).get (by cases isa <;> decide +kernel)
noncomputable def testCert := (check isa (tested isa) keepCurry (testFields isa) (expand := true)).get
  (by cases isa <;> decide +kernel)
noncomputable def claimCert := (check isa (.claim (claim isa)) keepTest (claimFields isa)).get
  (by cases isa <;> decide +kernel)

theorem swap_rejected : ((curried isa).decode (table isa) (curryFields isa true)).isSome ∧
    (check isa (curried isa) (retain isa) (curryFields isa true)).isNone := by cases isa <;> decide +kernel

theorem instance_rejected :
    (check isa (curried isa distinctArgs) (retain isa) (curryFields isa)).isNone := by cases isa <;> decide +kernel

/-- Reversing native equality preserves its truth function. The
ordered readback must still match the source. -/
theorem reverse_rejected : ((tested isa).decode (table isa) (testFields isa true)).isSome ∧
    (check isa (tested isa) keepCurry (testFields isa true) (expand := true)).isNone := by
  cases isa <;> decide +kernel

/-- Even retaining the foreign site cannot restore the named comparator
on the source side. Open its checked definition on the readback side. -/
theorem expansion_needed :
    (check isa (tested isa) (fun k => keepCurry k || retain isa k) (testFields isa)).isNone ∧
    (check isa (tested isa) keepCurry (testFields isa)).isNone := by cases isa <;> decide +kernel

theorem self_rejected :
    let xs := (testFields isa).take 4 ++ typeFields binary.body ++ ["const"] ++ testName isa ++ typeFields binary.body
    ((tested isa).decode (table isa) xs).isSome ∧
      (check isa (tested isa) keepCurry xs true).isNone := by cases isa <;> decide +kernel

private theorem installed : (build isa).files.jobs.any ToIsabelle.Basic.structuralJob := by cases isa <;> lem_rfl

theorem eq_law : Op.structural.Realized (world isa).frame := by
  obtain ⟨_, _, _, _, _, job, scope⟩ := ToIsabelle.Basic.structural_job (installed isa)
  exact ((project isa).structural job scope).2

theorem found : (world isa).lookup Op.structural.key = some ⟨_, (comparison isa).symbol⟩ :=
  (congrArg _ (keys isa).2.2.symm).trans (comparison isa).found

theorem computes (a b : Bool) : (test isa).apply Fin.elim0 a b =
    (comparison isa).apply (fun _ => prodCarrier ⟨Bool, false⟩ ⟨Bool, false⟩) (a,b) (true,false) := by
  cases isa <;> lem_rfl

theorem matches_iff (a b : Bool) : (test isa).apply Fin.elim0 a b = true ↔ (a,b) = (true,false) := by
  rw [computes]; exact (eq_law isa).shallow (comparison isa) (keys isa).2.2 _ _ _

theorem holds : (claim isa).Holds := by
  have h : (claim isa).claim.run = (test isa).apply Fin.elim0 true false := by cases isa <;> lem_rfl
  exact h.trans ((matches_iff isa true false).mpr rfl)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry
