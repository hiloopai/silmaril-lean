module

public import Silmaril.SSA.NativeEquations.Regions.Defs
public import Silmaril.SSA.LexEquations.Region.Thms
import Silmaril.Proofs.SSA.NativeEquations.SourceWords

/-! # Reconstructing the equation using the independent lexical presentation -/

public section

namespace SSA.NativeEquations.Words.Proofs

open LexEquations

variable {P E : Type} {fs gs : List (P ⊕ E)} {s t : Bool}

theorem lexical_sufficient (h : visible fs = visible gs ∧ s = t) :
    RegionEq (lexical fs s) (lexical gs t) := by
  obtain ⟨eq, rfl⟩ := h
  have e : ExprEq .paper (calls (Γ := []) fs) (calls gs) :=
    (paper_visible fs).trans (eq ▸ (paper_visible gs).symm)
  cases s
  · exact .let_congr e (.refl _ trivial)
  · refine .let_congr e (.refl _ ?_)
    refine ⟨trivial, ?_⟩
    intro A i
    cases i with
    | z => trivial
    | s i => cases i

end SSA.NativeEquations.Words.Proofs
