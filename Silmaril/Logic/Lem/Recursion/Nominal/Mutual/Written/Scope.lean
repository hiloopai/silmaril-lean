module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Labels
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Read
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

abbrev patterns : Forms [] := Pattern.Source.Form (ps := []) (v.resolver ns)
abbrev calls : Forms [] := Classes.Reconstruction.Form w (v.classes ns) ns []
abbrev imports : Forms [] := Read.Inline.Form w v.target ns []
abbrev forms : Forms [] :=
  Forms.sum (Forms.sum (Labels.Form ns) (v.patterns ns)) (Forms.sum (v.calls ns) (v.imports ns))

def code : Handler (v.forms ns) (Site.Code w.frag) :=
  Handler.sum
    (@Handler.sum [] (Labels.Form ns) (v.patterns ns) _ (Labels.code w) (Pattern.Source.code v.lists))
    (@Handler.sum [] (v.calls ns) (v.imports ns) _ Classes.Reconstruction.code Read.Inline.code)

def ready : Condition (v.forms ns) w.frag :=
  Condition.sum
    (@Condition.sum [] (Labels.Form ns) (v.patterns ns) _ (Labels.ok v.profile.patterns w) Pattern.Source.strict)
    (@Condition.sum [] (v.calls ns) (v.imports ns) _ Classes.Reconstruction.ready Read.Inline.ready)

/-- Keep the declared views. Read inline symbols and dictionaries
in the preceding model of the installation. -/
noncomputable def meaningAt (M : @Model w.types w.frag) (δ : TyEnv 0) : Handler (v.forms ns) (@Site.Value [] w.types δ) :=
  Handler.sum
    (@Handler.sum [] (Labels.Form ns) (v.patterns ns) _ (Labels.meaning δ) (Pattern.Source.meaning (ps := []) δ))
    (@Handler.sum [] (v.calls ns) (v.imports ns) _
      (Classes.Reconstruction.meaning (ps := []) M δ) (Read.Inline.meaning (ps := []) M δ))

noncomputable def meaning (δ : TyEnv 0) : Handler (v.forms ns) (@Site.Value [] w.types δ) :=
  v.meaningAt ns w.runtime δ

/-- The resolver still uses the declared views. Inline expansions must
implement their named symbols in the candidate, and strict patterns
must implement those views. Class arguments use the candidate model. -/
structure Laws (M : @Model w.types w.frag) : Prop where
  data : @Model.reduct w.types _ _ w.data M = @Data.model w.types
  lists : @Model.reduct w.types _ _ w.lists M = @Lists.model w.types
  patterns : ∀ δ, @Realizes [] (v.patterns ns) w.types _ M δ
    (Pattern.Source.code v.lists) Pattern.Source.strict (Pattern.Source.meaning (ps := []) δ)
  imports : ∀ e ∈ Read.Inline.equations w v.target ns, ToHOL.family.holds ⟨w.types, M⟩ e

def propose (go : Recur w ns []) : Read.Proposer w (v.code ns) (v.ready ns) :=
  let lib := v.profile.patternImports v.part w v.active v.carriers
  let pairs := Labels.propose (P := v.profile.patterns) lib.1 lib.2 go
  let cases := Pattern.Source.propose (v.resolver ns) v.lists (Pattern.Linker.lower go)
  let refs := Classes.Reconstruction.proposer (ps := []) w (v.classes ns) ns
  (pairs.sum cases).sum (refs.sum (Read.Inline.proposer v.target go))

end ScopeData
end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
