module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Read
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Example
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Example
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Whole proofs on checked Lem programs for HOL4 and Isabelle/HOL -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Example
open Elaboration
open scoped Shallow
set_option maxRecDepth 65000
variable (isa : Bool)

/-- The member order differs from the declaration order. One
recursive call changes the leading parameter. -/
theorem signed : Nonempty (Linked (Written.Example.visit isa) (Mutual.Example.prepared isa).groups) :=
  linked (Written.Example.visit isa) (.adapter _)

def source := Split.Example.inputs.link _ _ (Written.adapter (Split.Example.prepared isa)).hooks
  (by cases isa <;> lem_rfl)
def site := (site? (source isa).development ["Caml_typedef","definitions_snoc"]).get (by cases isa <;> lem_rfl)

/-- The two written equations end in different parameter names.
The family has only one exported member. -/
theorem split : Nonempty (Linked (site isa) (Split.Example.prepared isa).groups) :=
  linked (site isa) (.adapter _)

theorem operandCount : (Reconstruction.Whole.operands (site isa).node).length = 2 := by cases isa <;> lem_rfl

theorem consistent :
    ∃ b : Linked (site isa) (Split.Example.prepared isa).groups,
      Matches (Split.Example.prepared isa).groups (Split.Example.target isa) b.group.installation ∧ ∃! N, b.group.Assigns N := by
  obtain ⟨b⟩ := split isa
  exact ⟨b, b.group.matches, b.group.consistent⟩

/-- Every job of all three source files, including the ordinary client. -/
theorem batch :
    let a := Mutual.Example.prepared isa
    let b := (Written.Example.checked isa).development
    ∃ x : Reconstruction.Whole.BatchTree (profile a.groups (Mutual.Example.target isa))
      (Mutual.Example.target isa) Mutual.Example.inputs.val (Reconstruction.eraseBuild b),
      x.Matches (alignment a.groups (Mutual.Example.target isa)) :=
  (reader (Mutual.Example.prepared isa)).covers _ rfl (by cases isa <;> lem_rfl)

private def skipped := Mutual.Example.inputs.link _ _
  (Written.adapterFor (Mutual.Example.prepared false) (fun _ => false)).hooks (by lem_rfl)

/-- A successful link alone does not supply original equations. -/
example : ((reader (Mutual.Example.prepared false) (fun _ => false)).files?
    skipped.development.files rfl).isSome = false := by lem_rfl

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Example
