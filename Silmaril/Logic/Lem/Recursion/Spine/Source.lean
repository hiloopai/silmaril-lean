module

public import Silmaril.Logic.Lem.Recursion.Spine.Lowering
public import Silmaril.Logic.Lem.Recursion.Source.Clause
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Source rules for a curried function matching one list parameter -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core
open Elaboration (World Scope Publication DeclPremise)

def binder (p : Surface.Pattern) : Option String :=
  (Elaboration.simple p).map (·.1.val)

/-- If the tail shadows the matched parameter, omit exactly that
parameter from the lexical scope of the cons arm. -/
def reuse (args : List Surface.Pattern) (ix : Nat) (tl : String) : Bool :=
  args[ix]?.bind binder == some tl

def stepArgs (args : List Surface.Pattern) (ix : Nat) (tl : String) : List Surface.Pattern :=
  if reuse args ix tl then args.eraseIdx ix else args

/-- Exactly two disjoint list patterns. All binders remaining in
the scope of the cons arm must be distinct. -/
structure Split (ns : Elaboration.Namespace) (b : Source.Binding) (ix : Nat) where
  args : List Surface.Pattern
  hd : String
  tl : String
  base : Surface.Expr
  step : Surface.Expr
  head : ∃ x, b.head = .function x args
  shape : ∃ e x z c h t y ys,
    b.body.val = .cases (some e) [(z, base), (c, step)] ∧
    e.val = .ident ⟨x, []⟩ ∧ args[ix]?.bind binder = some x.val ∧
    z.val = .list [] ∧ c.val = .cons h t ∧
    Elaboration.simple h = some (y, none) ∧ Elaboration.simple t = some (ys, none) ∧
    y.val = hd ∧ ys.val = tl
  distinct : (tl :: hd :: (stepArgs args ix tl).filterMap binder).Nodup
  binders : ∀ x ∈ tl :: hd :: args.filterMap binder, ns.constructorAt [x] = none

variable {w : World} {s : Scope} {b : Source.Binding}

def Split.rhs {ns ix} (d : Split ns b ix) (e : Surface.Expr) : Surface.Expr :=
  Elaboration.curry d.args (Elaboration.annotate b.annotation e)

def Split.reuses {ns ix} (d : Split ns b ix) := reuse d.args ix d.tl

def Split.stepRhs {ns ix} (d : Split ns b ix) :=
  Elaboration.curry (stepArgs d.args ix d.tl) (Elaboration.annotate b.annotation d.step)

/-- Instantiate the local recursive parameter at the declared scheme.
The substitution shifts under binders, including those introduced by
the expression and pattern compilers. -/
def bindSelf {n d : Nat} {F : Fragment} {Γ : Ctx n d} {t : Ty n}
    (v : Term F (Γ.push t) t) : Term (F.sum (decl t)) Γ t :=
  Directives.Inline.apply (.lam (v.map Hom.left)) (self t)

/-- Typed arms in the immutable declaration frame. Formation of
each arm is a separate obligation under the *active* policy. -/
structure Plan (w : Elaboration.Frame) (s : Scope) (b : Source.Binding) where
  sig : Elaboration.Signature
  spec : s.pending.lookup (Source.name b) = some sig
  fresh : w.lookup (s.key (Source.name b)) = none
  visible : s.visible.values.lookup (Source.name b) = some (s.key (Source.name b))
  elt : Ty sig.params.length
  pos : Focus elt sig.result
  split : Split s.visible b pos.index
  separate : Source.name b ≠ split.hd ∧ Source.name b ≠ split.tl
  base : Term w.frag (one sig.result) sig.result
  step : Term w.frag ((stepCtx elt).push sig.result) (pos.stepType split.reuses)

namespace Plan

variable {v : Elaboration.Frame} (a : Plan v s b)

def arms : Arms v.frag a.elt a.sig.result :=
  ⟨a.pos, bindSelf a.base, bindSelf (a.pos.restore a.split.reuses a.step)⟩

def nil : DeclPremise v.frag :=
  ⟨s.visible, a.sig.params, [Source.name b], one a.sig.result,
    (a.split.rhs a.split.base).val, a.sig.result, a.base⟩

def cons : DeclPremise v.frag :=
  ⟨s.visible, a.sig.params, [Source.name b, a.split.tl, a.split.hd],
    (stepCtx a.elt).push a.sig.result, a.split.stepRhs.val, a.pos.stepType a.split.reuses, a.step⟩

/-- Definition extension on the fields visible to a declaration rule.
The abstract model and inline cache do not occur in a frame. -/
def output (u : Elaboration.Body v.frag a.sig.scheme) : Elaboration.Frame :=
  let pr : World := {
    frag := v.frag, data := v.data, lists := v.lists, lookup := v.lookup
    types := v.types, runtime := v.runtime, bodyAt := v.bodyAt, families := v.families
    model := fun [_] ty _ δ => (ty.body.denote δ).point }
  { (pr.extend (s.key (Source.name b)) a.sig.scheme u).frame with Note := v.Note, notes := v.notes }

end Plan

structure Origin (w : World) (s : Scope) (b : Source.Binding) extends Plan w.frame s b where
  baseChecked : DeclPremise.Lowered (w := w) toPlan.nil
  stepChecked : DeclPremise.Lowered (w := w) toPlan.cons

def Origin.world (o : Origin w s b) (u : Elaboration.Body w.frag o.sig.scheme) :=
  w.extend (s.key (Source.name b)) o.sig.scheme u

theorem Origin.output_eq (o : Origin w s b) (u : Elaboration.Body w.frag o.sig.scheme) :
    o.output u = (o.world u).frame := rfl

/-- Premises are exact and ordered. The linker must derive both in
the actual predecessor, even for an arm a client never selects. -/
def Step (t : Surface.Target) (v : Elaboration.Frame) (s : Scope) (d : Surface.Decl) (p : Publication)
    (after : Elaboration.Frame) (cs : List (DeclPremise v.frag)) : Prop :=
  match d.val with
  | .value (.recursive ts bs) =>
    ∃ (b : Source.Binding) (a : Plan v s b) (u : Elaboration.Body v.frag a.sig.scheme),
      bs = [b] ∧ Elaboration.selected t ts = true ∧ p = {values := [Source.name b]} ∧
      cs = [a.nil, a.cons] ∧ Nonempty (Compiled a.arms) ∧
      a.arms.Implements v.data v.lists u ∧ after = a.output u
  | _ => False

/-- A justified step includes the expression derivations from the
preceding world, which a declaration frame by itself cannot supply. -/
def Declares (t : Surface.Target) (w : World) (s : Scope)
    (d : Surface.Decl) (p : Publication) (after : Elaboration.Frame) : Prop :=
  ∃ (ts : Surface.Targets) (b : Source.Binding) (o : Origin w s b) (u : Elaboration.Body w.frag o.sig.scheme),
    d.val = .value (.recursive ts [b]) ∧ Elaboration.selected t ts = true ∧
    p = {values := [Source.name b]} ∧ Nonempty (Compiled o.arms) ∧ o.arms.Implements w.data w.lists u ∧
    after = (o.world u).frame

end Silmaril.Logic.Lem.Recursion.Spine
