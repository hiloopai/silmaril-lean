module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Binding.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # A single recursive binding, read with the function itself in scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder
open Core Reconstruction.Expression
open Elaboration (Scope World)

variable {ps : List String} {a b : Ty ps.length}

/-- The root retains the parameters and result annotation of the
binding. Global occurrences resolve in the original predecessor.
All uses of self have the same rigid type. -/
structure Origin (w : World) (s : Scope) (src : Source.Binding) (ps : List String) (a b : Ty ps.length) where
  specification : Spine.Specification s (Source.name src) ⟨ps, .arr a b⟩
  fresh : w.lookup (s.key (Source.name src)) = none
  noFamily : w.familyAt (s.key (Source.name src)) = none
  name : Surface.Name
  rhs : Surface.Expr
  original : Elaboration.bindingRhs src = some (name, rhs)
  named : name.val = Source.name src
  body : Body w.frag a b
  tree : Tree w.lookup s.visible ps (ordinary ps) [Source.name src] (one (.arr a b)) rhs.val (.arr a b)
  emits : tree.emit noForms = body

/-- Recheck the proposed arrow at the complete original expression,
then read the exact checked Core term. No search for a rank. -/
def read? (w : World) (s : Scope) (src : Source.Binding) (ps : List String) (a b : Ty ps.length)
    (spec : Spine.Specification s (Source.name src) ⟨ps, .arr a b⟩)
    (go : Elaboration.Recur w s.visible ps) : Option (Origin w s src ps a b) := do
  let x := Source.name src
  let t := Ty.arr a b
  match fresh : w.lookup (s.key x), fam : w.familyAt (s.key x), orig : Elaboration.bindingRhs src with
  | none, none, some (name, rhs) =>
    if ok : name.val = x then
      let .ok u := go [x] (one t) rhs (some t) | none
      let .ok v := Elaboration.requireType rhs.span t u | none
      let root ← Read.ordinary? w s.visible (ps := ps) [x] (one t) rhs.val v.term
      return ⟨spec, fresh, fam, name, rhs, orig, ok, v.term, root.val, root.property⟩
    else none
  | _, _, _ => none

namespace Origin
variable {w : World} {s : Scope} {src : Source.Binding} (o : Origin w s src ps a b)

/-- The exact written operand below the implicit lambdas and annotation. -/
def written : Binding.Focus o.tree src.body.val :=
  Binding.focus Binding.ordinary_exposes src o.original o.tree

theorem lowers : Elaboration.Lowers w s.visible ps [Source.name src] (one (.arr a b))
    o.rhs.val (.arr a b) o.body.erase :=
  o.emits ▸ o.tree.ordinary_lowers

variable {D : TypeModel} (M : Model w.frag) (δ : TyEnv ps.length)

/-- Directly interpret the source tree under any proposed self value. -/
def denote (f : Val δ a → Val δ b) : Val δ a → Val δ b :=
  o.tree.denote M δ noForms ((emptyEnv δ).push f)

variable (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)

include data lists in
theorem step_eq : step o.body M δ = o.denote M δ :=
  have eq : o.body.eval M δ = o.tree.denote M δ noForms := o.emits ▸ o.tree.ordinary_eval δ data lists
  funext fun f => congrFun eq ((emptyEnv δ).push f)

/-- Discharge the dependence premise on the source side. -/
def descent (order : WellFoundedRelation (Val δ a)) [test : DecidableRel order.rel]
    (h : Local (o.denote M δ) order.rel) : Descent o.body M δ :=
  ⟨order, test, (o.step_eq M δ data lists).symm ▸ h⟩

include data lists in
theorem solution_iff (h : Descent o.body M δ) (f : Val δ a → Val δ b) :
    f = o.denote M δ f ↔ f = h.eval := by
  rw [← o.step_eq M δ data lists]; exact h.determines f

/-- Satisfaction of the restored equation expresses the source law at
every instance, even without existence or uniqueness. -/
theorem targets_source_iff (N : Model (w.frag.sum (Spine.decl (.arr a b))))
    (hd : (N.reduct Hom.left).reduct w.data = Data.model)
    (hl : (N.reduct Hom.left).reduct w.lists = Lists.model) :
    ClosedTargets (sides o.body) N ↔
      ∀ η, let f := N _ (.inr .fresh) η
        f = o.denote (N.reduct Hom.left) η f := by
  rw [targets_iff]; unfold solutions
  exact forall_congr' fun η => by rw [o.step_eq _ η hd hl]; rfl

end Origin
end Silmaril.Logic.Lem.Recursion.HigherOrder
