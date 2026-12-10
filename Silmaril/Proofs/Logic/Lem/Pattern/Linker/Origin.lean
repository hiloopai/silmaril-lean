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

theorem declaration_after {w z : World} {s : Scope} {d : Surface.Decl} {p : Publication}
    {c : Premise w.frag []} (h : declaration P w.frame s d p v.frame c) (f : Extension v z) :
    declaration P w.frame s d p z.frame c := by
  obtain ⟨lib, ev, src, rhs, hl, hd, a, pat, hp, u, hr, ht, pub, hc, binds⟩ := h
  exact ⟨lib, ev, src, rhs, hl, f.types_eq.trans hd, a, pat, hp, u, hr, ht, pub, hc, binds.map f⟩

theorem source_bindings {inputs : List Surface.File} (b : DevelopmentWith (rulesWith P target D) D inputs)
    {k : Key} {ts : Surface.Targets} {binding : Surface.Binding Surface.Expr}
    (occ : InSources inputs k (.value (.plain ts binding))) (on : selected target ts = true)
    (pattern : bindingRhs binding = none) :
    SourceBindings P b.world k (.value (.plain ts binding)) := by
  rcases b.defined occ on with ⟨_, _, _, _, h, _⟩ | ⟨s, span, p, path, ok, w, i, f, fresh, _⟩
  · exact nomatch pattern.symm.trans h
  obtain ⟨r, policy, rule⟩ := i.justified
  have eq : r = rulesWith P target D :=
    Option.some.inj (policy.symm.trans ((i.extension.comp f).rules_eq.symm.trans b.files.extension.rules_eq))
  subst r
  rcases rule with bad | ⟨cs, ⟨c, rfl, spec⟩, children⟩
  · exact bad.elim
  have rhs : Justified w s.visible c := children _ (.head _)
  refine ⟨w, i.extension.comp f, s, span, p, c, path, ok, fun x hx => (fresh x hx).1,
    rhs, ?_, declaration_after spec f⟩
  rw [Term.erase_map]
  exact Lowers.map (i.extension.comp f) rhs

end Silmaril.Logic.Lem.Pattern.Linker.Proofs
