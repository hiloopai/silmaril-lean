module

public import Silmaril.Logic.Lem.Pattern.Partial.Function.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.Function

/-! # Recover the exact function rows from a composed lowering -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Function
open Core Elaboration Linker
variable {P : Profile} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {rows : Expression.Rows} {r : Ty ps.length}

theorem governedPoint {q} (h : GovernedExpr P q (.cases none rows)) :
    GovernedExpr P (Partial.rules P q) (.cases none rows) :=
  ⟨h.direct, fun g => g.elim h.children (fun ⟨_, _, eq, _⟩ => nomatch eq)⟩

theorem governedParameter {q} (h : GovernedExpr P q (.cases none rows)) :
    GovernedExpr P (Parameter.rules P q) (.cases none rows) :=
  ⟨h.direct, fun g => g.elim h.children (fun lam => nomatch lam)⟩

/-- Both covered and completed functions obey the same first-hit or
miss law. Each body stays justified across the world extension. -/
theorem origin {q : Rules} {v : World} {t : Term v.frag Γ r}
    (only : GovernedExpr P q (.cases none rows)) (hr : v.rules = some (Partial.Function.rules P q))
    (h : Lowers v ns ps ls Γ (.cases none rows) r t.erase) :
    ∃ (w : World) (f : Extension w v) (u : Term w.frag Γ r) (cs : List (Premise w.frag ps)),
      t = u.map f.hom ∧ Step P w.frame ns ps ls Γ (.cases none rows) r u cs ∧
      ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase :=
  Proofs.origin only hr h

end Silmaril.Logic.Lem.Pattern.Partial.Function
