module

public import Silmaril.Logic.Lem.Standard.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Composition.Thms

namespace Silmaril.Logic.Lem.Pattern.Linker.Proofs
open Core Elaboration

variable {P : Profile} {target : Surface.Target} {e : Surface.ExprNode} {ts : Surface.Targets}
  {b : Surface.Binding Surface.Expr} {D : TypeModel}

private theorem boolean (he : Encloses e) : GovernedExpr P (Directives.Linker.BooleanTokens.rules target) e :=
  ⟨fun h => by cases h <;> cases he <;> contradiction, fun h => h.elim⟩

private theorem combinators (he : Encloses e) : GovernedExpr P (Directives.Linker.Examples.combinators target) e :=
  ⟨fun h => by cases h <;> cases he <;> contradiction, fun h => h.elim⟩

private theorem recursion : Governed P (Recursion.Source.policy target) (.value (.plain ts b)) :=
  ⟨fun h => (nomatch Recursion.Source.policy_form h), fun h => h.elim⟩

private theorem relations : Governed P (Indreln.Source.Adapter.policy target) (.value (.plain ts b)) :=
  ⟨fun ⟨_, a, _⟩ => (nomatch a.original), fun h => h.elim⟩

private theorem numericExpr (D : TypeModel) (he : Encloses e) : GovernedExpr P (Numeric.Adapter.rules target D) e :=
  ⟨fun h => by cases h; cases he; contradiction,
   fun ⟨_, h⟩ => by cases h <;> cases he <;> contradiction⟩

private theorem numericDecl (D : TypeModel) (hn : bindingRhs b = none) :
    Governed P (Numeric.Adapter.rules target D) (.value (.plain ts b)) := by
  refine ⟨?_, fun h => h.elim⟩
  intro f s span p v h
  cases h with
  | spec hs => cases hs
  | binding _ ha _ => exact nomatch hn.symm.trans ha

private theorem noSugar (he : Encloses e) (h : Sugar.Adapter.handles e = true) : False := by
  cases he with
  | here hn => cases e <;> contradiction
  | _ => cases h

private theorem collections (h : Sugar.Sets.Realizes D) (Q : Sugar.Adapter.Profile) (he : Encloses e) :
    GovernedExpr P (Sugar.Adapter.standardRules target h Q) e :=
  ⟨fun bad => bad, fun st => (noSugar he st.1).elim⟩

private theorem lists : Governed P (Library.Lists.rules target) (.value (.plain ts b)) :=
  ⟨fun h => (nomatch h.2.1), fun h => h.elim⟩

private theorem fieldExpr (a : Datatype.Adapter.Prepared) (he : Encloses e) :
    GovernedExpr P (Directives.Linker.Field.rules a target) e :=
  let h := GovernedExpr.directives (P := P) (target := target) he
  ⟨h.direct, h.children⟩

private theorem fieldDecl (a : Datatype.Adapter.Prepared) (hn : bindingRhs b = none) :
    Governed P (Directives.Linker.Field.rules a target) (.value (.plain ts b)) :=
  let h := Governed.directives (P := P) (target := target) (ts := ts) hn
  ⟨h.direct, fun step => step.elim h.children fun bad => nomatch bad⟩

public theorem standardExpr (p : Standard.Prepared target) (he : Encloses e) :
    GovernedExpr p.patterns p.rules e := by
  unfold Standard.Prepared.rules
  apply GovernedExpr.union
  · refine ⟨fun h => ?_, fun h => (p.noImportStep h).elim⟩
    obtain ⟨_, _, rfl, _⟩ := p.importReference h
    cases he; contradiction
  unfold Standard.Prepared.sourceRules Standard.Prepared.coreRules
    Standard.Prepared.termRules Standard.Prepared.syntaxRules Standard.Prepared.viewRules
  repeat' apply GovernedExpr.union
  all_goals first
    | exact .self
    | exact .classes he
    | exact .datatype p.groups he
    | exact .library _ he
    | exact fieldExpr p.groups he
    | exact .ordering he
    | exact boolean he
    | exact combinators he
    | exact collections p.sets p.sugar he
    | exact numericExpr _ he
    | exact ⟨fun h => h, fun h => h.elim⟩

public theorem standardDecl (p : Standard.Prepared target) (hn : bindingRhs b = none) :
    Governed p.patterns p.rules (.value (.plain ts b)) := by
  unfold Standard.Prepared.rules
  apply Governed.union
  · refine ⟨fun h => ?_, fun h => (p.noImportDeclStep h).elim⟩
    have named := p.importBinding h
    simp [hn] at named
  unfold Standard.Prepared.sourceRules Standard.Prepared.coreRules
    Standard.Prepared.termRules Standard.Prepared.syntaxRules Standard.Prepared.viewRules
  repeat' apply Governed.union
  all_goals first
    | exact .self
    | exact .classes hn
    | exact .datatype p.groups
    | exact .library _ hn
    | exact fieldDecl p.groups hn
    | exact .ordering
    | exact recursion
    | exact relations
    | exact lists
    | exact numericDecl _ hn
    | exact ⟨fun h => h, fun h => h.elim⟩

end Silmaril.Logic.Lem.Pattern.Linker.Proofs
