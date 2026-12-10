module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Proofs

open Core Elaboration

variable {P : Profile} {target : Surface.Target} {D : TypeModel} {v : World}
  {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {e : Surface.ExprNode} {a : Ty ps.length} {code : Linked v.frag ps.length ls.length}

theorem origin (h : Lowers v ns ps ls Γ e a code) (hr : v.rules = some (rulesWith P target D))
    (he : needsStep e) : Origin P v ns ps ls Γ e a code := by
  cases h with
  | adapter w f _ _ hw rule =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact rule.elim
  | step w f _ t cs hw rule children =>
    rw [Option.some.inj (hw.symm.trans (f.rules_eq.symm.trans hr))] at rule
    exact ⟨w, f, t, cs, rfl, rule, children⟩
  | lam _ dom _ =>
    obtain ⟨_, _, eq, _⟩ := dom
    exact nomatch he.symm.trans eq
  | letIn eq _ _ => exact nomatch he.symm.trans eq
  | _ => cases he

end Silmaril.Logic.Lem.Pattern.Linker.Proofs
