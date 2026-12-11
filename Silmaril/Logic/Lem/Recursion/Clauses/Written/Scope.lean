module

public import Silmaril.Logic.Lem.Recursion.Clauses.Adapter
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Written.Inputs.Saved
public import Silmaril.Logic.Lem.Pattern.Source.Completion.Whole
public import Silmaril.Logic.Lem.Pattern.Source.Binding.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Binding
public import Silmaril.Logic.Lem.Reconstruction.Whole.Bundle

/-! # Opening checked recursive operands in the actual expression policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Written
open Core Elaboration Reconstruction Expression
open Pattern.Source.Completion
open Expression.Read.Combined
variable {t : Surface.Target} {w : World} {s : Scope} {ps : List String}

attribute [local irreducible] Lem.Standard.Prepared.rules

/-- Keep the original policy and type model. Miss permissions require
explicit evidence in that policy and only apply in this file. -/
structure Lexicon (w : World) (t : Surface.Target) where
  prepared : Standard.Prepared t
  host : Elaboration.Rules
  component : Component prepared.rules host prepared.types
  on : w.rules = some host
  types : w.types = prepared.types
  file : String

namespace Lexicon
variable (v : Lexicon w t) (s : Scope) (ps : List String)

abbrev forms : Forms ps := Scoped.forms v.prepared v.component w s.visible ps v.file
abbrev code : Handler (v.forms s ps) (Site.Code w.frag) := Scoped.code _ _ _ _ _ _
abbrev ready : Condition (v.forms s ps) w.frag := Scoped.ready _ _ _ _ _ _
noncomputable abbrev meaning (δ : TyEnv ps.length) : Handler (v.forms s ps) (@Site.Value ps w.types δ) :=
  Scoped.meaning _ _ _ _ _ _ δ

theorem licensed : Licensed w s.visible (v.code s ps) (v.ready s ps) := Scoped.licensed _ _ _ _ _ _

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types; Realizes w.runtime δ (v.code s ps) (v.ready s ps) (v.meaning s ps δ) :=
  Scoped.realizes _ _ _ _ _ _ δ

theorem extra : Binding.Exposes (Extra v.prepared v.component w s.visible ps v.file) := by
  rintro ⟨ls, Γ, e, a⟩ _ _ (_ | ⟨_, _, _, _, tag⟩)
  · exact Pattern.Source.binding_exposes _ ‹_›
  · cases tag <;> trivial

theorem exposes : Binding.Exposes (v.forms s ps) :=
  Binding.Exposes.sum (Guarded.binding_exposes _ _ _ _) (extra v s ps)

abbrev Reader := Read.Reader w s.visible (v.code s ps) (v.ready s ps)
abbrev Result := @Read.Result w s.visible ps (v.forms s ps) (v.code s ps) (v.ready s ps)

def read (hooks : Hooks (some v.host) v.prepared.types)
    (grant : Permit v.prepared.patterns v.host) (fuel : Nat) : v.Reader s ps :=
  let base := Guarded.proposerWith v.prepared w s.visible ps v.component v.on v.types fuel hooks
  let opt := Extra.proposer v.prepared v.component w v.on v.types s.visible ps v.file hooks grant none fuel
  Read.read _ _ _ _ (base.sum opt).step fuel

end Lexicon

variable {X : Forms ps} {d : Surface.Decl} {e : Surface.ExprNode}

def context (u : Binding.Body w.lookup s.visible X e) : Whole.Context :=
  ⟨ps, u.locals, u.ctx, u.type, X⟩

/-- A list of located bodies. Equality of the entire projection
preserves occurrences and order even if two bodies are identical. -/
abbrev Entry (w : World) (s : Scope) (X : Forms ps) :=
  (e : Surface.Expr) × Binding.Body w.lookup s.visible X e.val

structure Entries (w : World) (s : Scope) (X : Forms ps) (d : Surface.Decl) where
  bodies : List (Entry w s X)
  ordered : bodies.map Sigma.fst = Whole.operands d.val

namespace Entries
variable (es : Entries w s X d) (i : Fin (Whole.operands d.val).length)

def body : Binding.Body w.lookup s.visible X ((Whole.operands d.val).get i).val :=
  let j := i.cast ((congrArg List.length es.ordered.symm).trans (List.length_map ..))
  have same : (es.bodies.get j).1 = (Whole.operands d.val).get i := by
    simp only [j, List.get_eq_getElem, Fin.val_cast, ← es.ordered, List.getElem_map]
  congrArg (fun e : Surface.Expr => e.val) same ▸ (es.bodies.get j).2

def plan : Whole.Plan d := fun j => .single (context (es.body j))

def trees : es.plan.Trees w s := fun j _ => (es.body j).tree
end Entries
end Silmaril.Logic.Lem.Recursion.Clauses.Written
