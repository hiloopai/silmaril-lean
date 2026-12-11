module

public import Silmaril.Logic.Lem.Pattern.Linker.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Policy
public import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Defs
public import Silmaril.Logic.Lem.Library.Adapter.Defs

import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Composition

/-! # Pattern semantics in combined source policies

These components cannot bypass the pattern rules on required nodes.
Compose the facts with `GovernedExpr.self`, `Governed.self` and their
`union` theorems before applying `origin_in` or `source_bindings_in`.
-/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker
open Core Elaboration

variable {P : Profile} {target : Surface.Target} {e : Surface.ExprNode} {ts : Surface.Targets}
  {b : Surface.Binding Surface.Expr}

theorem GovernedExpr.classes (he : Encloses e) : GovernedExpr P (Classes.Adapter.rules target) e :=
  Proofs.classesExpr he

theorem Governed.classes (hn : bindingRhs b = none) :
    Governed P (Classes.Adapter.rules target) (.value (.plain ts b)) :=
  Proofs.classesDecl hn

theorem GovernedExpr.datatype (A : Datatype.Adapter.Prepared) (he : Encloses e) :
    GovernedExpr P (A.rules target) e :=
  Proofs.datatypeExpr A he

theorem Governed.datatype (A : Datatype.Adapter.Prepared) :
    Governed P (A.rules target) (.value (.plain ts b)) :=
  Proofs.datatypeDecl A

theorem GovernedExpr.library (D : TypeModel) (he : Encloses e) :
    GovernedExpr P (Library.Adapter.rules target D) e :=
  Proofs.libraryExpr D he

theorem Governed.library (D : TypeModel) (hn : bindingRhs b = none) :
    Governed P (Library.Adapter.rules target D) (.value (.plain ts b)) :=
  Proofs.libraryDecl D hn

theorem GovernedExpr.directives (he : Encloses e) : GovernedExpr P (Directives.Linker.rules target) e :=
  Proofs.directivesExpr he

theorem Governed.directives (hn : bindingRhs b = none) :
    Governed P (Directives.Linker.rules target) (.value (.plain ts b)) :=
  Proofs.directivesDecl hn

theorem GovernedExpr.ordering (he : Encloses e) :
    GovernedExpr P (Directives.Linker.OrderingTokens.rules target) e :=
  ⟨fun h => by cases h; cases he; contradiction, fun h => h.elim⟩

theorem Governed.ordering :
    Governed P (Directives.Linker.OrderingTokens.rules target) (.value (.plain ts b)) :=
  ⟨fun h => (nomatch h.1), fun ⟨_, _, _, h, _⟩ => nomatch h⟩

variable {w v : World} {r : Rules}
  {ns : Namespace} {ps ls : List String} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- For a qualified definition or instance field, `ChildOf` identifies both
dictionary locals and type parameters. Their lengths need not reduce to
the dimensions of the class scheme. -/
theorem class_origin {u : Term w.frag Γ a} {c : DeclPremise w.frag}
    (hc : Classes.Adapter.ChildOf ns ps ls e u c) (hl : c.Lowered (w := w))
    (ext : Extension w v) (hr : v.rules = some r)
    (only : ∀ {node}, Encloses node → GovernedExpr P r node) (he : Encloses e) :
    EnclosedOrigin P v ns ps ls e (u.map ext.hom) := by
  cases hc
  apply enclosed_origin _ hr only he
  rw [Term.erase_map]; exact Lowers.map ext hl

end Silmaril.Logic.Lem.Pattern.Linker
