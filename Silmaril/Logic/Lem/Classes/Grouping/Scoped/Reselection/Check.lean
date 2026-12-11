module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection.Thms

/-! # Deciding retention where ordered search and symbol comparison succeed -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection
open Core Lem.Reconstruction.Expression
open Classes.Reconstruction.Indexed (Call)
open CrossTarget (Spine)
open CrossTarget.Scheduled (Site)

variable {t : Surface.Target} {ss : Elaboration.Sources} {d : Spine t ss} (a : Site d.world)
    {ps ls : List String} {Γ : Ctx ps.length ls.length} {f x : Surface.Expr} {b : Ty ps.length}
    (ys : Final d) (c : Call a.before a.prior.context a.scope.visible ps ls Γ f x b)

def fresh? (i : Fin c.ref.symbol.needs.length) (depth := 64) :
    Option {p : Evidence d.world.frag (c.ref.symbol.signature.goals c.ref.args i) //
      Choice ys.val (c.inst.args (c.ref.symbol.needs.get i).param).val p ∧
        ∀ q ∈ p.requirements, (Adapter.dictionaries ls Γ q).isSome} := do
  let ⟨p, h⟩ ← choose ys.val depth _ (c.inst.args (c.ref.symbol.needs.get i).param).val
  if ok : ∀ q ∈ p.requirements, (Adapter.dictionaries ls Γ q).isSome then return ⟨p, h, ok⟩ else none

def Check.all? {k : Nat} {P : Fin k → Prop} (f : ∀ i, Option (Decidable (P i))) :
    Option (Decidable (∀ i, P i)) := do
  let ds ← collect f
  letI := ds
  return inferInstance

def Check.and? {P Q : Prop} (left : Option (Decidable P)) (right : Option (Decidable Q)) :
    Option (Decidable (P ∧ Q)) := do
  let p ← left
  let q ← right
  return @instDecidableAnd P Q p q

open Check (and? all?)

/-- A negative decision requires successful, locally supplied re-selection.
A missing prerequisite, slot or comparison gives no decision. -/
def checkCall? (depth := 64) : Option (Decidable (Retained a ys c)) :=
  all? fun i => do
    let fresh ← fresh? a ys c i depth
    let old := (c.ref.dicts.tree i).map a.through.hom
    let cmp := d.world.symbolEq
    if ok : sameTree cmp old old then
      return decidable_of_iff (sameTree cmp old fresh.val = true)
        ((sameTree_iff ok).trans
          ⟨fun e => (congrArg (Choice ys.val _) e).mpr fresh.property.1, fun h => h.unique fresh.property.1⟩)
    else none

def walk (depth : Nat) {ls : List String} {Γ : Ctx ps.length ls.length}
    {node : Surface.ExprNode} {b : Ty ps.length} :
    (u : Tree a.before.lookup a.scope.visible ps (Form a.before a.prior.context a.scope.visible ps) ls Γ node b) →
    Option (Decidable (u.Meets code (condition a ys)))
  | .form (.call c, _) cs => and? (checkCall? a ys c depth) (all? fun i => walk depth (cs i))
  | .bool | .global .. | .var .. | .nil => some (isTrue trivial)
  | .paren x | .block x | .typed _ x | .binop x | .cons x | .lam _ _ x => walk depth x
  | .app x y | .letIn _ x y | .pair x y | .tuple x y | .list x y => and? (walk depth x) (walk depth y)
  | .ite x y z => and? (walk depth x) (and? (walk depth y) (walk depth z))

variable {path : Elaboration.Key} {sig : Elaboration.Signature} {needs : List (Requirement sig.params.length)}

/-- Load the final table once. No caller-supplied method, key, set of
occurrences or candidate order enters this check. -/
def check? (v : Installed d path sig needs) (depth := 64) : Option (Decidable (Preserved v)) := do
  let ys ← Adapter.load d.world d.finalInventory.context.factories
  let result ← walk v.source.origin.site ys depth v.body.result.tree
  letI := result
  return decidable_of_iff _ (preserved_iff v ys).symm

/-- Turn a computed Boolean observation into a proof or a refutation. -/
theorem verdict {v : Installed d path sig needs} {depth} {b : Bool}
    (h : (check? v depth).map (fun dec => @decide _ dec) = some b) : Preserved v ↔ b := by
  obtain ⟨dec, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (@decide_eq_true_iff _ dec).symm

end Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection
