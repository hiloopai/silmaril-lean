module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Check

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs
open Core

variable {w : Elaboration.World} {m : Nat} {σ : Signature 0 m} {ctx : Context w [] σ}
  {ls : List String} {Γ : Ctx 0 ls.length} {e : Surface.ExprNode}

theorem directLinks (p : Mapped.Body ctx ls Γ e) (h : usesLists p ≠ true) :
    PremiseLinks ctx ls Γ e p.direct := by
  induction p with
  | ordinary _ ok => exact ok
  | each => exact (h rfl).elim
  | paren _ ih => exact .paren (ih h)
  | block _ ih => exact .block (ih h)
  | both op ok _ _ ih jh =>
    simp only [usesLists, Bool.or_eq_true, ne_eq, not_or] at h
    exact .both op ok (ih h.1) (jh h.2)

end Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs
