module

public import Silmaril.Logic.Lem.Recursion.Examples.Machine.Exports
public import Silmaril.Logic.Lem.Core.ToHOL.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Recover the closed Core definitions from the PPC link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Machine
open Core Elaboration
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project value
variable (isa : Bool) (o : Op)

abbrev world := (project isa).development.world

def runtime : @Model (types isa) (world isa).frag :=
  (world isa).runtimeAt (project isa).development.files.extension.types_eq

def term : Term (world isa).frag Fin.elim0 o.scheme.body :=
  Indreln.Binders.global (value isa o).symbol

def saved? := (world isa).bodyAt (value isa o).key

/-- The three list functions are definitions. The natural countdown
is installed as a primitive with a bounded iteration certificate. -/
theorem hasBody : (saved? isa o).isSome = decide (o ≠ .fix) := by
  cases isa <;> cases o <;> lem_rfl

def saved (h : o ≠ .fix) := (saved? isa o).get (by rw [hasBody]; exact decide_eq_true h)

theorem sameScheme (h : o ≠ .fix) : (saved isa o h).scheme = o.scheme :=
  congrArg Sigma.fst (Option.some.inj ((saved isa o h).found.symm.trans (value isa o).found))

/-- Translate the actual saved body when available. At `fix` translate
a reference to the designated countdown interpretation. -/
def program : Elaboration.Body (world isa).frag o.scheme :=
  if h : o ≠ .fix then
    cast (congrArg (Elaboration.Body (world isa).frag) (sameScheme isa o h)) (saved isa o h).term
  else term isa o

theorem no_self (h : o ≠ .fix) : ∀ r ∈ ToHOL.refs (program isa o), r.scheme ≠ o.scheme := by
  have ok : (ToHOL.refs (program isa o)).all (fun r => decide (r.scheme ≠ o.scheme)) = true := by
    cases o <;> first | exact (h rfl).elim | (cases isa <;> lem_rfl)
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp ok r hr)

end
end Silmaril.Logic.Lem.Recursion.Examples.Machine
