module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Defs

/-! # A two-argument conditional with a saturated call in its false branch -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.RankedBody
open Core Reconstruction Reconstruction.Expression
open Elaboration (World Scope Extension)
open Indreln.Binders (rename)

variable {w v : World} {s : Scope} {b : Source.Binding} (o : Ranked.Plan w.frame s b)

abbrev ls := [o.split.y.val, o.split.x.val]
abbrev ctx := Ranked.params o.input o.acc
abbrev shift := Directives.Inline.shift (one o.input) o.acc

def operand (e : Surface.Expr) (t : Ty 0) : Site [] := ⟨ls o, ctx o, e.val, t⟩

/-- The actual test, return expression, new key and accumulator, in
that order. The split retains the three located call nodes and checks
the unshadowed callee against the visible pending name. -/
def children : Fin 4 → Site [] :=
  Fin.cases (operand o o.split.test .bool) (Fin.cases (operand o o.split.base o.out)
    (Fin.cases (operand o o.split.key o.input) (fun _ => operand o o.split.update o.acc)))

def terms : ∀ i, (children o i).Code w.frag :=
  Fin.cases (rename (shift o) o.arms.stop)
    (Fin.cases o.arms.result (Fin.cases (rename (shift o) o.arms.next) (fun _ => o.arms.update)))

inductive Branch (o : Ranked.Plan w.frame s b) : Forms [] where
  | call : Branch o (operand o b.body o.out) (children o)

variable {I : TypeModel} {δ : TyEnv 0}

def meaning (f : Val δ o.input → Val δ o.acc → Val δ o.out) : Handler (Branch o) (Site.Value δ)
  | _, _, _, .call, cs, ρ => if (show Bool from cs 0 ρ) then cs 1 ρ else f (cs 2 ρ) (cs 3 ρ)

structure Parts (o : Ranked.Plan w.frame s b) where
  forms : Forms []
  code : Handler forms (Site.Code w.frag)
  ok : Condition forms w.frag
  licensed : Licensed w s.visible code ok
  part : (i : Fin 4) → Read.Result w s.visible code ok
    (children o i).locals (children o i).ctx (children o i).node (terms o i)

variable {o} (r : Parts o)

def Parts.context : Whole.Context :=
  ⟨[], ls o, ctx o, o.out, Forms.sum (Branch o) r.forms⟩

def Parts.tree : r.context.Tree w s.visible b.body.val :=
  .form (.inl (.call (o := o))) (fun i => (r.part i).tree.mapForms Forms.right)

def Parts.value (M : Model w.frag) (δ : TyEnv 0) (m : Handler r.forms (Site.Value δ))
    (f : Val δ o.input → Val δ o.acc → Val δ o.out) (x : Val δ o.input) (y : Val δ o.acc) : Val δ o.out :=
  r.tree.denote (ps := []) M δ (Handler.sum (meaning o f) m) (((emptyEnv δ).push x).push y)

def Parts.Equation (N : Model (w.frag.sum o.signature.fragment))
    (m : ∀ δ : TyEnv 0, Handler r.forms (Site.Value δ)) : Prop :=
  ∀ δ x y, let f := N _ (.inr (.fn 0)) δ
    f x y = r.value (N.reduct Hom.left) δ (m δ) f x y

def Parts.Realized (after : Elaboration.Frame) : Prop :=
  letI := w.types
  ∃ total : ∀ δ, o.arms.group.Total w.runtime δ,
    let N := o.arms.group.extend w.runtime total
    after = o.output N ∧ GroupTargets o.arms.group N ∧ ∃ m,
      (∀ δ, Realizes (ps := []) w.runtime δ r.code r.ok (m δ)) ∧ r.Equation N m

inductive Contract (t : Surface.Target) : Whole.Contract where
  | ranked {w v : World} (f : Extension w v) {s span ts b} {o : Ranked.Plan w.frame s b}
      (r : Parts o) (active : Elaboration.selected t ts = true) (admit : Ranked.Admitted o v.frame) :
      Contract t f s (decl span ts [b]) {values := [Source.name b]} (singleton b r.context)

inductive Aligned (t : Surface.Target) {C : Whole.Contract} {w v : World} {f : Extension w v} {s : Scope} :
    {d : Surface.Decl} → {p : Elaboration.Publication} → Whole.Installation C f s d p → Prop where
  | ranked {span ts b} {o : Ranked.Plan w.frame s b} (r : Parts o)
      (active : Elaboration.selected t ts = true) (admit : Ranked.Admitted o v.frame)
      {u : Whole.Installation C f s (decl span ts [b]) {values := [Source.name b]}}
      (plan : u.plan = singleton b r.context)
      (exactTrees : HEq u.trees (singletonTrees (span := span) (ts := ts) r.tree))
      (law : r.Realized v.frame) :
      Aligned t u

include r in
theorem Parts.aligned {C : Whole.Contract} {span ts t} (f : Extension w v)
    (active : Elaboration.selected t ts = true) (admit : Ranked.Admitted o v.frame)
    (law : r.Realized v.frame)
    (inc : ∀ q, Contract t f s (decl span ts [b]) {values := [Source.name b]} q →
      C f s (decl span ts [b]) {values := [Source.name b]} q) :
    ∃ x : Whole.Installation C f s (decl span ts [b]) {values := [Source.name b]}, Aligned t x :=
  ⟨⟨_, inc _ (.ranked f r active admit), singletonTrees r.tree⟩, .ranked r active admit rfl HEq.rfl law⟩

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.RankedBody
