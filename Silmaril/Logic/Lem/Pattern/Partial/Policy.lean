module

public import Silmaril.Logic.Lem.Pattern.Partial.Standard
public import Silmaril.Logic.Lem.Standard.Thms

/-! # Recover match, collection and recursion rules after opting in -/

public section
namespace Silmaril.Logic.Lem.Standard.Prepared
open Core Elaboration

variable {t : Surface.Target} (p : Prepared t)

theorem pointOrigin {v : World} {ns ps ls Γ src rows b} {u : Term v.frag Γ b}
    (hr : v.rules = some p.pointRules) (h : Lowers v ns ps ls Γ (.cases (some src) rows) b u.erase) :
    ∃ (w : World) (f : Extension w v) (z : Term w.frag Γ b) (cs : List (Premise w.frag ps)),
      u = z.map f.hom ∧ Pattern.Partial.Step p.patterns w.frame ns ps ls Γ (.cases (some src) rows) b z cs ∧
      ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase :=
  Pattern.Partial.origin (p.governsPatterns trivial) hr h

theorem functionOrigin {v : World} {ns ps ls Γ rows b} {u : Term v.frag Γ b}
    (hr : v.rules = some p.functionRules) (h : Lowers v ns ps ls Γ (.cases none rows) b u.erase) :
    ∃ (w : World) (f : Extension w v) (z : Term w.frag Γ b) (cs : List (Premise w.frag ps)),
      u = z.map f.hom ∧ Pattern.Partial.Function.Step p.patterns w.frame ns ps ls Γ (.cases none rows) b z cs ∧
      ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase :=
  Pattern.Partial.Function.origin (p.governsPatterns trivial) hr h

/-- At a first non-simple parameter, recover the ordered row and every body obligation. -/
theorem parameterOrigin {v : World} {ns ps ls Γ x xs rhs b} {u : Term v.frag Γ b}
    (hr : v.rules = some p.parameterRules) (hx : simple x = none)
    (h : Lowers v ns ps ls Γ (.lambda (x :: xs) rhs) b u.erase) :
    ∃ (w : World) (f : Extension w v) (z : Term w.frag Γ b) (cs : List (Premise w.frag ps)),
      u = z.map f.hom ∧ Pattern.Partial.Parameter.Step p.patterns w.frame ns ps ls Γ (.lambda (x :: xs) rhs) b z cs ∧
      ∀ c ∈ cs, Lowers v ns ps c.locals c.ctx c.node c.type (c.term.map f.hom).erase :=
  Pattern.Partial.Parameter.origin (p.governsPatterns hx) hr hx h

theorem pointGovernsSugar : Sugar.Adapter.Governed p.sugar p.pointRules := by
  intro f ns ps ls Γ e he a u
  obtain ⟨no, step⟩ := p.governsSugar f ns ps ls Γ e he a u
  exact ⟨no, fun cs h => h.elim (step cs) (fun ⟨_, _, eq, _⟩ => by cases eq; cases he)⟩

theorem pointGovernsRecursion (ts bs) :
    Recursion.Source.Governed p.pointRules (.value (.recursive ts bs)) :=
  let lift (q : Rules) (d) (h : Recursion.Source.Governed q d) :
    Recursion.Source.Governed (Pattern.Partial.rules p.patterns q) d := h
  lift p.rules _ (p.governsRecursion ts bs)

end Silmaril.Logic.Lem.Standard.Prepared
