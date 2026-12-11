module

public import Silmaril.Logic.Lem.Pattern.Partial.Parameter.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.Parameter

/-! # The first hit or designated point at the saturated application -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Parameter
open Core Elaboration Linker
open Expression (packed pack)

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n k : Nat} {l : Locals n} {r : Ty n}

theorem curried_iff (R : Resolver M n) (L : Includes M Lists.model) (ts : Ctx n (k+1))
    (cs : List (Clause M l (packed ts) r)) (δ : TyEnv n) (ρ : Env δ l.ctx) (xs : Env δ ts) (y : Val δ r) :
    Curried.uncurry δ ts r ((curried R L ts cs).eval M δ ρ) xs = y ↔
      Returns δ ρ (pack δ ts xs) cs (r.denote δ).point y :=
  let h := Proofs.returns R L ts cs δ ρ xs
  ⟨fun e => e ▸ h, h.unique⟩


variable {P : Profile} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {p : Surface.Pattern} {qs : List Surface.Pattern} {rhs : Surface.Expr} {b : Ty ps.length}

/-- When the first parameter is non-simple, the ordinary lambda rule
cannot apply. Both the strict and the optional rule imply this origin. -/
theorem origin {q : Rules} {v : World} {t : Term v.frag Γ b}
    (only : GovernedExpr P q (.lambda (p :: qs) rhs)) (hr : v.rules = some (Parameter.rules P q))
    (hp : simple p = none) (h : Lowers v ns ps ls Γ (.lambda (p :: qs) rhs) b t.erase) :
    ∃ (w : World) (f : Extension w v) (u : Term w.frag Γ b) (cs : List (Premise w.frag ps)),
      t = u.map f.hom ∧ Step P w.frame ns ps ls Γ (.lambda (p :: qs) rhs) b u cs ∧
      ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase :=
  Proofs.origin only hr hp h

end Silmaril.Logic.Lem.Pattern.Partial.Parameter
