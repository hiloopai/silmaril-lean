module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Labels
public import Silmaril.Logic.Lem.Pattern.Source.Standard
public import Silmaril.Logic.Lem.Classes.Reconstruction.Read

/-! # Pattern clauses and class references in original nominal equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration Reconstruction.Expression

/-- The declaration's visible views and dictionary inventory. The resolver
and the class context are determined by the same installed component. -/
structure ScopeData (w : World) where
  target : Surface.Target
  profile : Standard.Prepared target
  rules : Elaboration.Rules
  part : Component profile.rules rules profile.types
  active : w.rules = some rules
  carriers : w.types = profile.types

namespace ScopeData
variable {w : World} (v : ScopeData w) (ns : Namespace)

def classes := (Classes.Adapter.inventory ((v.profile.classes.trans v.part).readNotes v.active) ns).context
def resolver := Pattern.Source.resolver v.profile v.part w v.active v.carriers ns []
def lists := w.listsIncludes v.active rfl

abbrev arms : Forms [] := Pattern.Source.Form (ps := []) (v.resolver ns)
abbrev calls : Forms [] := Classes.Reconstruction.Form w (v.classes ns) ns []
abbrev forms : Forms [] := Forms.sum (Labels.Form ns) (Forms.sum (v.arms ns) (v.calls ns))

def code : Handler (v.forms ns) (Site.Code w.frag) :=
  @Handler.sum [] (Labels.Form ns) _ _ (Labels.code w)
    (@Handler.sum [] (v.arms ns) (v.calls ns) _ (Pattern.Source.code v.lists) Classes.Reconstruction.code)

def ready : Condition (v.forms ns) w.frag :=
  @Condition.sum [] (Labels.Form ns) _ _ (Labels.ok v.profile.patterns w)
    (@Condition.sum [] (v.arms ns) (v.calls ns) w.frag Pattern.Source.strict Classes.Reconstruction.ready)

noncomputable def meaning (δ : TyEnv 0) : Handler (v.forms ns) (@Site.Value [] w.types δ) :=
  @Handler.sum [] (Labels.Form ns) _ _ (Labels.meaning δ)
    (@Handler.sum [] (v.arms ns) (v.calls ns) _ (Pattern.Source.meaning (ps := []) δ) (Classes.Reconstruction.meaning (ps := []) w.runtime δ))

def propose (go : Recur w ns []) : Read.Proposer w (v.code ns) (v.ready ns) :=
  let lib := v.profile.patternImports v.part w v.active v.carriers
  (Labels.propose (P := v.profile.patterns) lib.1 lib.2 go).sum
    ((Pattern.Source.propose (v.resolver ns) v.lists (Pattern.Linker.lower go)).sum
      (Classes.Reconstruction.proposer w (v.classes ns) ns))

theorem licensed : Licensed w ns (v.code ns) (v.ready ns) := by
  let part := v.profile.casePart (v.profile.syntaxPart (v.profile.expressionPart.trans v.part))
  let pat := (Component.right (a := v.profile.viewRules) (b := Pattern.Linker.rulesWith v.profile.patterns v.target v.profile.types) rfl).trans part
  intro q n qs tag children
  exact Licensed.sum (Labels.licensed v.active pat.rules) (Licensed.sum (Pattern.Source.standard_licensed v.profile v.part w v.active v.carriers ns [])
    (Classes.Reconstruction.licensed (v.profile.classes.trans v.part) v.active rfl)) tag children

theorem realizes (δ : TyEnv 0) : @Realizes [] (v.forms ns) w.types w.frag w.runtime δ (v.code ns) (v.ready ns) (v.meaning ns δ) := by
  let _ := w.types
  have data := w.dataLaw (by simp [v.active])
  intro q n qs tag children
  exact Realizes.sum (Labels.realizes (ns := ns) (P := v.profile.patterns) _ data δ)
    (Realizes.sum (Pattern.Source.realizes (R := v.resolver ns) (ps := []) v.lists δ) (Classes.Reconstruction.realizes (ns := ns) (ctx := v.classes ns) (ps := []) _ δ data)) tag children

end ScopeData
end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
