module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Syntax.Defs
import Silmaril.Proofs.Logic.Milawa.ClauseRewrite.Live.Syntax

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.Syntax

theorem quoteRange_lookup (sigma : Substitution) (name : String) :
    (quoteRange sigma).lookup name = (sigma.lookup name).map (Term.quote ∘ Level8.EqTrace.termObject) := by
  induction sigma with
  | nil => rfl
  | cons entry rest ih =>
    change List.lookup name ((entry.1, .quote (Level8.EqTrace.termObject entry.2)) :: quoteRange rest) = _
    simp only [List.lookup]; split <;> simp_all

theorem checkRestrictions_passed (defs : List Definition) (depth : Nat)
    (quoted : Substitution) (restrictions : List Term) :
    checkRestrictions defs depth quoted restrictions = some .passed ↔
      ∀ term ∈ restrictions, ∃ value ≠ Object.nil,
        evaluate defs depth (term.substitute (extendGroundingSigma term quoted)) = some (some value) :=
  Proofs.checkRestrictions_passed defs depth quoted restrictions

end Silmaril.Milawa.ClauseRewrite.Live.Syntax
