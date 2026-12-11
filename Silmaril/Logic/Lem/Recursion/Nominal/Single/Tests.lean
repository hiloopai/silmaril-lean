module

public import Silmaril.Logic.Lem.Recursion.Nominal.Single.Read
public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Example
public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Example
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Examples
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Checked original match operands in both target selections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Single.Tests
open Elaboration CrossTarget.Scheduled Reconstruction.Whole
open scoped Shallow
set_option maxRecDepth 65000
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules} {fs : List Surface.File}
    (dev : DevelopmentWith r P.types fs) (k : Elaboration.Key)

/-- At an actual scheduled installation, with a solution at the
runtime and a checked law for primitive variations. -/
def Checked (P : Datatype.Adapter.Prepared) (t : Surface.Target) {r fs}
    (dev : DevelopmentWith r P.types fs) (k : Elaboration.Key) : Prop :=
  ∃ a ∈ sites dev.files, k ∈ a.pub.values.map a.scope.key ∧
    ∃ j : Single.Job P t a.install.extension a.scope a.decl a.pub,
      j.Solves (a.after.runtimeAt a.install.extension.types_eq) ∧
      ∀ policy, Standard.Denotation.Whole.inputLaw policy (meaning P t) j.installation

def find? (R : InstallReaderAt (Matches P t) (some r) P.types) : Option (PLift (Checked P t dev k)) :=
  (sites dev.files).attach.findSome? fun ⟨a, mem⟩ =>
    if pub : k ∈ a.pub.values.map a.scope.key then do
      let ⟨hit⟩ ← R (a.through.rules_eq.symm.trans dev.files.extension.rules_eq)
        (a.through.types_eq.symm.trans dev.files.extension.types_eq) a.install
      return ⟨by
        obtain ⟨_, j, _⟩ := hit
        exact ⟨a, mem, pub, j, j.runtime, fun _ => input_law j.installation ⟨j, rfl⟩⟩⟩
    else none

variable (isa : Bool)

open Collect.Example in
theorem collector : Checked (prepared isa).groups (Collect.Example.target isa) (Collect.Example.dev isa) key :=
  ((find? (Collect.Example.dev isa) key (collect? (part isa))).get (by cases isa <;> lem_rfl)).down

open Predicate.Example in
theorem withPrior : Checked (prepared isa).groups (Predicate.Example.target isa) (Predicate.Example.dev isa) key :=
  ((find? (Predicate.Example.dev isa) key (predicate? (part isa))).get (by cases isa <;> lem_rfl)).down

open Traversal.Cmm in
theorem labeled : Checked (prepared isa).groups (Traversal.Cmm.target isa) (Traversal.Cmm.dev isa) key :=
  ((find? (Traversal.Cmm.dev isa) key (traversal? (selectedPart isa))).get (by cases isa <;> lem_rfl)).down

open Traversal.Cmm in
example : (find? (Traversal.Cmm.dev isa) ["List","all"] (traversal? (selectedPart isa))).isSome = false := by
  cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Recursion.Nominal.Single.Tests
