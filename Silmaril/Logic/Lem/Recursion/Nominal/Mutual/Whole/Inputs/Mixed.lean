module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Combined
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Example
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Reading the original split equations and a nested match in their client -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Example
open Elaboration Reconstruction.Expression.Read.Combined Standard.Denotation.Whole
open scoped Shallow
set_option maxRecDepth 65000
variable (isa : Bool)

/-- All installations and all client jobs, including the ordered
match on the result of two successive calls. -/
theorem split :
    let a := Split.Example.prepared isa
    let t := Split.Example.target isa
    let b := (Whole.Example.source isa).development
    ∃ x : Reconstruction.Whole.BatchTree (Guarded.profile a (profile a.groups t).install)
      t Split.Example.inputs.val (Reconstruction.eraseBuild b),
      x.Matches (withInputLaw (combinedAlignment a) (batchMeaning a.groups t) Development.pinned) :=
  (combined (Split.Example.prepared isa)).covers _ rfl rfl (by cases isa <;> lem_rfl)

example : ((pinnedReader (Split.Example.prepared false)).files?
    (Whole.Example.source false).development.files rfl).isSome = false := by lem_rfl

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Example
