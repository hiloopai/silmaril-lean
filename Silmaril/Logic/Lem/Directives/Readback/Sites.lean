module

public import Silmaril.Logic.Lem.Directives.Inactive.Replacement.Source

/-! # Exact native syntax sites, independent of the linker's acceptance policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback
open CrossTarget Elaboration Inactive.Replacement

/-- Include backend quotations anywhere inside a substituted type or
expression, infix tokens and formats. An empty RHS is an availability
directive. An empty quoted token still requires interpretation. -/
def native? : Surface.DeclNode → Option Surface.Target
  | .directive (.typeRep t _ _ rhs) => if Quotation.ty rhs.val then some t else none
  | .directive (.termRep t _ _ _ rhs) => if foreign rhs then some t else none
  | _ => none

/-- Use a predicate on destinations to inspect selected or skipped
syntax. A built-in token with a checked interpretation is still listed. -/
def sites (fs : List Surface.File) (includeTarget : Surface.Target → Bool) :=
  (declarations fs).filter fun a => (native? a.2.val).any includeTarget

variable {fs : List Surface.File} {pick : Surface.Target → Bool}
    {path : Key} {l : Surface.Span} {dst : Surface.Target} {id : Surface.Path}

theorem type_iff {xs rhs} :
    (path, ⟨l, .directive (.typeRep dst id xs rhs)⟩) ∈ sites fs pick ↔
      (path, ⟨l, .directive (.typeRep dst id xs rhs)⟩) ∈ declarations fs ∧
        pick dst ∧ Quotation.ty rhs.val := by
  cases h : Quotation.ty rhs.val <;> simp [sites, native?, h]

theorem term_iff {kind xs rhs} :
    (path, ⟨l, .directive (.termRep dst kind id xs rhs)⟩) ∈ sites fs pick ↔
      (path, ⟨l, .directive (.termRep dst kind id xs rhs)⟩) ∈ declarations fs ∧
        pick dst ∧ foreign rhs := by
  cases h : foreign rhs <;> simp [sites, native?, h]

theorem outstanding_term {kind xs rhs ts} :
    (path, ⟨l, .directive (.termRep dst kind id xs rhs)⟩) ∈ outstanding fs ts ↔
      (path, ⟨l, .directive (.termRep dst kind id xs rhs)⟩) ∈ sites fs (fun t => !ts.contains t) := by
  simp only [outstanding_iff, term_iff, Bool.not_eq_true']

end Silmaril.Logic.Lem.Directives.Readback
