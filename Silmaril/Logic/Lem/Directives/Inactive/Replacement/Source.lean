module

public import Silmaril.Logic.Lem.Directives.Inactive.Check
public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Quotation

/-! # Foreign syntax in Lem term representations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inactive.Replacement
open Elaboration CrossTarget

def foreign : Surface.TermRep → Bool
  | .replacement e => quoted e
  | .operator .. | .special .. => true
  | .undefined => false

/-- Return the complete source sites left to another backend, including
partly quoted expressions. Selected sites have their own linker obligations. -/
def outstanding (fs : List Surface.File) (selections : List Surface.Target) : List (Key × Surface.Decl) :=
  (declarations fs).filter fun p => match p.2.val with
    | .directive (.termRep dst _ _ _ rep) => !selections.contains dst && foreign rep
    | _ => false

theorem outstanding_iff {fs selections path l dst kind id xs rep} :
    (path, ⟨l, .directive (.termRep dst kind id xs rep)⟩) ∈ outstanding fs selections ↔
      (path, ⟨l, .directive (.termRep dst kind id xs rep)⟩) ∈ declarations fs ∧
        selections.contains dst = false ∧ foreign rep := by
  simp [outstanding]

end Silmaril.Logic.Lem.Directives.Inactive.Replacement
