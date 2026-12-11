module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Scope

import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.ScopeData.Proofs
open Core Elaboration Reconstruction.Expression
variable {w : World} (v : ScopeData w) (ns : Namespace)

private def patternPart :=
  let eq : v.profile.viewRules.target = (Pattern.Linker.rulesWith v.profile.patterns v.target v.profile.types).target := rfl
  (Component.right eq).trans (v.profile.casePart (v.profile.syntaxPart (v.profile.expressionPart.trans v.part)))

private theorem directives : (Directives.Linker.rules v.target).Included v.rules :=
  let inc := Read.Combined.includesInline v.profile
  let outer := v.part.rules
  ⟨inc.1.trans outer.1, fun w ns ps ls Γ e a b h => outer.2.1 w ns ps ls Γ e a b (inc.2.1 _ _ _ _ _ _ _ _ h),
   fun w s d p z h => outer.2.2.1 w s d p z (inc.2.2.1 _ _ _ _ _ h),
   fun w ns ps ls Γ e a b cs h => outer.2.2.2 w ns ps ls Γ e a b cs (inc.2.2.2 _ _ _ _ _ _ _ _ _ h)⟩

theorem licensed : Licensed w ns (v.code ns) (v.ready ns) := fun tag cs =>
  Licensed.sum (Licensed.sum (Labels.licensed v.active (patternPart v).rules)
    (Pattern.Source.standard_licensed v.profile v.part w v.active v.carriers ns []))
    (Licensed.sum (Classes.Reconstruction.licensed (v.profile.classes.trans v.part) v.active rfl)
      (Read.Inline.licensed (directives v) v.active)) tag cs

theorem realizesAt {M : @Model w.types w.frag} (h : v.Laws ns M) (δ : TyEnv 0) :
    @Realizes [] _ w.types _ M δ (v.code ns) (v.ready ns) (v.meaningAt ns M δ) :=
  letI := w.types
  fun op cs => Realizes.sum (Realizes.sum (Labels.realizes M h.data δ) (h.patterns δ))
    (Realizes.sum (Classes.Reconstruction.realizes (ps := []) (ctx := v.classes ns) M δ h.data)
      (Read.Inline.realizes (ps := []) ⟨w.types, M⟩ h.imports δ)) op cs

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.ScopeData.Proofs
