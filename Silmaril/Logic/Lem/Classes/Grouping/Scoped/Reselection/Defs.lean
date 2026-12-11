module

public import Silmaril.Logic.Lem.Classes.Grouping.Scoped.Installed
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Indexed

/-! # Re-selection at the original scoped calls of a linked definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection
open Core Lem.Reconstruction.Expression
open Classes.Reconstruction.Indexed (Call)
open CrossTarget (Spine)
open CrossTarget.Scheduled (Site)

variable {F : Fragment} {n : Nat}

attribute [local instance] CrossTarget.Private.profileEq

/-- A positive comparison of typed factories and every ordered child.
At a common goal each factory determines its own type arguments. -/
def sameTree (cmp : F.SymbolEq) {g : Goal n} (p q : Evidence F g) : Bool := go p q
where
  go : {g h : Goal n} → Evidence F g → Evidence F h → Bool
    | _, _, .need _, .need _ => true
    | _, _, .use r _ _ xs, .use s _ _ ys =>
      if e : r.profile = s.profile then
        (cmp _ (e ▸ r.factory) s.factory).isSome &&
          decide (∀ i, go (xs i) (ys (Fin.cast (congrArg (fun p => p.spec.needs.length) e) i)) = true)
      else false
    | _, _, .need _, .use .. | _, _, .use .., .need _ => false

variable {t : Surface.Target} {ss : Elaboration.Sources} {d : Spine t ss} (a : Site d.world)
    {ps ls : List String} {Γ : Ctx ps.length ls.length} {f x : Surface.Expr} {b : Ty ps.length}

/-- Contains the actual loaded entries, in final priority order. -/
abbrev Final (d : Spine t ss) :=
  {ys // Adapter.Installed d.world d.finalInventory.context.factories ys}

variable (ys : Final d) (c : Call a.before a.prior.context a.scope.visible ps ls Γ f x b)

/-- Keep the call's original source shape and each selected factory. -/
def Retained : Prop :=
  ∀ i, Choice ys.val (c.inst.args (c.ref.symbol.needs.get i).param).val ((c.ref.dicts.tree i).map a.through.hom)

/-- Some factory, possibly below the root, has a distinct viable
predecessor in the final table indexed by source tuple arity. -/
def Displaced (ts : List (Entry (origins d.world.frag))) : Prop :=
  ∃ (i : Fin c.ref.symbol.needs.length) (ks : List (Entry (origins a.before.frag)))
    (e : Evidence (origins a.before.frag)
      ⟨(c.ref.symbol.needs.get i).cls, (c.inst.args (c.ref.symbol.needs.get i).param).val⟩),
    Table c.ref.entries ks ∧ Selected ks e ∧ Restores e (c.ref.dicts.tree i) ∧
      CrossTarget.Scheduled.Shadowed ts (e.map (G := origins d.world.frag) (fun _ => Entry.map a.through.hom))

def condition : Condition (Form a.before a.prior.context a.scope.visible ps) a.before.frag
  | _, _, _, (.call c, _), _ => Retained a ys c

variable {path : Elaboration.Key} {sig : Elaboration.Signature} {needs : List (Requirement sig.params.length)}

/-- Quantify only over calls encountered in the exact installed body,
including calls in operands and under local binders. -/
def Preserved (v : Installed d path sig needs) : Prop :=
  ∃ ys : Final d, v.body.result.tree.Meets code (condition v.source.origin.site ys)

/-- Interpret the original constrained head with dictionaries supplied
by the final search. Require success at every local assignment. -/
def Uses {T : TypeModel} (N : @Model T d.world.frag) (δ : TyEnv ps.length)
    (m : Handler (Form a.before a.prior.context a.scope.visible ps) (Lem.Reconstruction.Expression.Site.Value δ)) :
    Condition (Form a.before a.prior.context a.scope.visible ps) a.before.frag
  | _, _, _, (.call (ls := ls) (Γ := Γ) c, ks), _ =>
    ∀ children ρ, ∃ ds : Env δ (c.ref.symbol.signature.domains c.ref.args),
      (∀ i, Adapter.ValueAt N δ ρ (Adapter.dictionaries ls Γ).env ys.val (c.ref.symbol.signature.goals c.ref.args i)
        (c.inst.args (c.ref.symbol.needs.get i).param) (ds i)) ∧
      m (.call c, ks) children ρ =
        c.operands.values δ (c.ref.symbol.meaning (N.reduct a.through.hom) δ c.ref.args ds) (fun i => children i ρ)

open Classes.Reconstruction.Linked (qualified namedValues)

/-- Reinterpret the identified source body. Lexical bindings, ordinary
globals and specializations stay fixed. Only the search table changes. -/
def Denotes (v : Installed d path sig needs) {T : TypeModel} (N : @Model T d.world.frag)
    (δ : TyEnv sig.params.length) (xs : Env δ ((qualified sig needs).domains Ty.param)) (z : Val δ sig.result) : Prop :=
  let a := v.source.origin.site
  ∃ (rs : Final d) (m : Handler (Form a.before a.prior.context a.scope.visible sig.params)
    (Lem.Reconstruction.Expression.Site.Value δ)),
    v.body.result.tree.Meets code (Uses a rs N δ m) ∧
      z = v.body.result.tree.denote (N.reduct a.through.hom) δ m (namedValues (qualified sig needs) xs)

end Silmaril.Logic.Lem.Classes.Grouping.Scoped.Reselection
