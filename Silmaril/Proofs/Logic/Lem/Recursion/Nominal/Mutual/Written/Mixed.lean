module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Scope

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.ScopeData.Proofs
open Core Elaboration Reconstruction.Expression
variable {w : World} (v : ScopeData w) (ns : Namespace)

private def patternPart :=
  let eq : v.profile.viewRules.target = (Pattern.Linker.rulesWith v.profile.patterns v.target v.profile.types).target := rfl
  (Component.right eq).trans (v.profile.casePart (v.profile.syntaxPart (v.profile.expressionPart.trans v.part)))

private theorem directives : (Directives.Linker.rules v.target).Included v.rules :=
  ⟨v.part.rules.1, fun _ _ _ _ _ _ _ _ h => v.part.rules.2.1 _ _ _ _ _ _ _ _ (.inr (.inr (.inr (.inl (.inr h))))),
   fun _ _ _ _ _ h => v.part.rules.2.2.1 _ _ _ _ _ (.inr (.inr (.inr (.inl (.inr h))))),
   fun _ _ _ _ _ _ _ _ _ h => v.part.rules.2.2.2 _ _ _ _ _ _ _ _ _ (.inr (.inr (.inr (.inl (.inr h)))))⟩

theorem licensed : Licensed w ns (v.code ns) (v.ready ns) := fun tag cs =>
  Licensed.sum (Licensed.sum (Labels.licensed v.active (patternPart v).rules)
    (Pattern.Source.standard_licensed v.profile v.part w v.active v.carriers ns []))
    (Licensed.sum (Classes.Reconstruction.licensed (v.profile.classes.trans v.part) v.active rfl)
      (Expanded.licensed (directives v) v.active)) tag cs

theorem realizes (δ : TyEnv 0) :
    @Realizes [] (v.forms ns) w.types w.frag w.runtime δ (v.code ns) (v.ready ns) (v.meaning ns δ) :=
  letI := w.types
  have data := w.dataLaw (by simp [v.active])
  fun tag cs => Realizes.sum
    (Realizes.sum (Labels.realizes (P := v.profile.patterns) _ data δ)
      (Pattern.Source.realizes (ps := []) (R := v.resolver ns) v.lists δ))
    (Realizes.sum (Classes.Reconstruction.realizes (ps := []) (ctx := v.classes ns) _ δ data)
      (Expanded.realizes (ps := []) δ)) tag cs

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.ScopeData.Proofs
