module

public import Silmaril.Logic.Lem.Pattern.Linker.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Policy
public import Silmaril.Logic.Lem.Directives.Linker.Defs
public import Silmaril.Logic.Lem.Library.Adapter.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Proofs
open Core Elaboration

variable {P : Profile} {target : Surface.Target} {e : Surface.ExprNode} {ts : Surface.Targets}
  {b : Surface.Binding Surface.Expr}

private theorem noResolved {w : World} {ns ls u} (he : Encloses e) (h : Resolved w ns ls e u) :
    False := by
  induction h with
  | lam _ hp _ _ ih => cases he with
    | here hn => exact nomatch hn.symm.trans hp
    | lam hn => exact ih hn
  | letIn hp _ _ _ _ _ => cases he with | here hn => exact nomatch hn.symm.trans hp
  | paren _ ih => cases he with
    | here hn => cases hn
    | paren hn => exact ih hn
  | block _ ih => cases he with
    | here hn => cases hn
    | block hn => exact ih hn
  | _ => cases he with | here hn => cases hn

theorem classesExpr (he : Encloses e) : GovernedExpr P (Classes.Adapter.rules target) e := by
  constructor
  · intro f ns ps ls Γ a t rule
    cases rule with
    | mk _ _ _ h =>
      obtain ⟨_, _, _, res, _⟩ := h
      exact noResolved he res
    | numeral => cases he with | here hn => cases hn
  · intro f ns ps ls Γ a t cs rule
    cases rule <;> cases he with | here hn => cases hn

theorem classesDecl (hn : bindingRhs b = none) :
    Governed P (Classes.Adapter.rules target) (.value (.plain ts b)) := by
  constructor
  · intro f s span p v rule
    cases rule with
    | mk _ _ _ _ h =>
      cases h with
      | cls _ h _ _ _ => cases h
      | instanceDef _ _ h _ _ _ => cases h
      | inactive _ h => cases h
      | specification _ _ _ _ h => cases h
      | replacement _ _ _ _ _ h _ _ _ _ => cases h
      | value _ _ _ h _ _ => exact nomatch hn.symm.trans h
  · intro f s span p v cs rule
    cases rule with
    | mk _ _ _ _ h =>
      cases h with
      | factory _ _ _ h _ _ _ _ => cases h
      | inactive _ _ _ h => cases h
      | value _ h _ _ _ =>
        cases h with
        | value _ _ _ _ h _ _ => exact nomatch hn.symm.trans h
        | replacement _ _ _ _ h _ _ => cases h

theorem datatypeExpr (A : Datatype.Adapter.Prepared) (he : Encloses e) :
    GovernedExpr P (A.rules target) e := by
  constructor
  · exact fun h => h
  · intro f ns ps ls Γ a t cs rule
    cases rule with
    | split child h =>
      generalize child.1.val = node at h
      cases h <;> cases he with | here hn => cases hn
    | _ => cases he with | here hn => cases hn

theorem datatypeDecl (A : Datatype.Adapter.Prepared) :
    Governed P (A.rules target) (.value (.plain ts b)) :=
  ⟨fun ⟨_, _, _, h, _⟩ => (nomatch h), fun rule => rule.elim⟩

theorem libraryExpr (D : TypeModel) (he : Encloses e) :
    GovernedExpr P (Library.Adapter.rules target D) e := by
  constructor
  · rintro f ns ps ls Γ a t ⟨_, lit⟩
    cases lit <;> cases he with | here hn => cases hn
  · exact fun rule => rule.elim

theorem libraryDecl (D : TypeModel) (hn : bindingRhs b = none) :
    Governed P (Library.Adapter.rules target D) (.value (.plain ts b)) := by
  constructor
  · rintro f s span p v ⟨_, decl⟩
    cases decl with
    | symbol origin _ _ =>
      cases origin with
      | external h _ => cases h
      | boolean h _ _ _ _ => simp [Library.Boolean.binding?, hn] at h
  · exact fun rule => rule.elim

theorem directivesExpr (he : Encloses e) : GovernedExpr P (Directives.Linker.rules target) e := by
  constructor
  · intro f ns ps ls Γ a t rule
    cases rule
    cases he with | here hn => cases hn
  · intro f ns ps ls Γ a t cs rule
    cases rule
    cases he with | here hn => cases hn

private theorem noPlainPlan (hn : bindingRhs b = none) {s cmd}
    (h : Directives.Linker.Plans target s (.value (.plain ts b)) cmd) : False := by
  cases h with
  | template h =>
    cases h with
    | binding h _ _ _ _ => cases h
    | aliasDefinition _ h _ _ _ _ => exact nomatch hn.symm.trans h
  | typeRep h => cases h

theorem directivesDecl (hn : bindingRhs b = none) :
    Governed P (Directives.Linker.rules target) (.value (.plain ts b)) := by
  constructor
  · intro f s span p v rule
    cases rule <;> exact noPlainPlan hn (by assumption)
  · intro f s span p v cs rule
    cases rule <;> exact (noPlainPlan hn (by assumption)).elim

end Silmaril.Logic.Lem.Pattern.Linker.Proofs
