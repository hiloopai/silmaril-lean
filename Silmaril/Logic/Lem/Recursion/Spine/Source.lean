module

public import Silmaril.Logic.Lem.Recursion.Spine.Lowering
public import Silmaril.Logic.Lem.Recursion.Source.Clause
public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Defs

/-! # Source rules for a curried function matching one list parameter -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core
open Elaboration (World Scope Publication DeclPremise)

def binder (p : Surface.Pattern) : Option String :=
  (Elaboration.simple p).map (·.1.val)

/-- Does the tail shadow the matched parameter? -/
def reuse (args : List Surface.Pattern) (ix : Nat) (tl : String) : Bool :=
  args[ix]?.bind binder == some tl

/-- If either part of the pattern shadows the matched parameter, omit
exactly that parameter when forming the cons arm. -/
def stepArgs (args : List Surface.Pattern) (ix : Nat) (tl : String) (headShadows : Bool := false) :
    List Surface.Pattern :=
  if reuse args ix tl || headShadows then args.eraseIdx ix else args

abbrev Row := Surface.Pattern × Surface.Expr

/-- Inspect the outer constructor through grouping parentheses only.
In particular, do not discard type annotations or aliases. -/
def rowPattern : Surface.PatternNode → Surface.PatternNode
  | .paren ⟨_, q⟩ => rowPattern q
  | q => q
  termination_by structural p => p

/-- A cons pattern with its original head pattern and right-hand side.
Keeping the original row allows the rule to account for every arm in order. -/
structure ConsArm (ns : Elaboration.Namespace) (live : List String) (tl : String) where
  row : Row
  pat : Surface.Pattern
  shape : ∃ t ys, rowPattern row.1.val = .cons pat t ∧ Elaboration.simple t = some (ys, none) ∧ ys.val = tl
  distinct : (Lem.Pattern.Linker.names ns pat ++ tl :: live).Nodup

/-- Exactly one nil row. The cons rows stay in source order on both
sides of it. They must agree on the tail name and the visibility of
the matched parameter in the common step context. -/
structure Split (ns : Elaboration.Namespace) (b : Source.Binding) (ix : Nat) where
  args : List Surface.Pattern
  tl : String
  base : Surface.Expr
  headShadows : Bool
  rows : List (ConsArm ns ((stepArgs args ix tl headShadows).filterMap binder) tl)
  nonempty : rows ≠ []
  head : ∃ x, b.head = .function x args
  shape : ∃ e x z before after,
    b.body.val = .cases (some e) (before ++ (z, base) :: after) ∧
    rows.map ConsArm.row = before ++ after ∧ e.val = .ident ⟨x, []⟩ ∧
    args[ix]?.bind binder = some x.val ∧ rowPattern z.val = .list [] ∧
    ∀ arm ∈ rows, (Lem.Pattern.Linker.names ns arm.pat).contains x.val = headShadows
  simple : ∀ p ∈ args, (binder p).isSome
  distinct : (Source.name b :: args.filterMap binder).Nodup
  binders : ∀ x ∈ tl :: args.filterMap binder, ns.constructorAt [x] = none

variable {w : World} {s : Scope} {b : Source.Binding}

def Split.rhs {ns ix} (d : Split ns b ix) (e : Surface.Expr) : Surface.Expr :=
  Elaboration.curry d.args (Elaboration.annotate b.annotation e)

def Split.reuses {ns ix} (d : Split ns b ix) := reuse d.args ix d.tl || d.headShadows

def Split.heads {ns ix} (d : Split ns b ix) : List (Surface.Pattern × Surface.Expr) :=
  d.rows.map fun arm =>
    (arm.pat, Elaboration.curry (stepArgs d.args ix d.tl d.headShadows) (Elaboration.annotate b.annotation arm.row.2))

def headLambda? (ns : Elaboration.Namespace) : List (Surface.Pattern × Surface.Expr) → Option Surface.Expr
  | [(p, rhs)] => if Lem.Pattern.Linker.needsPattern ns p then none else some (Elaboration.curry [p] rhs)
  | _ => none

/-- Abstract the head so that no generated name can capture a source
identifier. A single variable lambda needs no pattern adapter. -/
def Split.stepRhs {ns ix} (d : Split ns b ix) : Surface.Expr :=
  let rows := d.heads
  (headLambda? ns rows).getD ⟨b.body.span, .cases none rows⟩

/-- Instantiate the local recursive parameter at the declared scheme.
The substitution shifts under binders, including those introduced by
the expression and pattern compilers. -/
def bindSelf {n d : Nat} {F : Fragment} {Γ : Ctx n d} {t : Ty n}
    (v : Term F (Γ.push t) t) : Term (F.sum (decl t)) Γ t :=
  Directives.Inline.apply (.lam (v.map Hom.left)) (self t)

/-- A pending specification is binding. An unsigned name must be fresh
in its own block, with no competing family or constructor. An opened
value at a different key can be shadowed by the recursive local.
An inferred type cannot reconstruct ambiguous tuple grouping. Both
cases still require derivations of the two arms at the same scheme. -/
inductive Specification (s : Scope) (x : String) (sig : Elaboration.Signature) : Prop
  | signed : s.pending.lookup x = some sig → s.visible.values.lookup x = some (s.key x) → Specification s x sig
  | inferred : s.pending.lookup x = none → s.available x →
      (s.exports.values.lookup x = none ∧ s.visible.values.lookup x ≠ some (s.key x)) →
      s.visible.constructorAt [x] = none → TupleShape.clear sig.result → Specification s x sig

theorem Specification.pending {s : Scope} {x sig t} (h : Specification s x sig)
    (ht : s.pending.lookup x = some t) : sig = t := by
  cases h <;> simp_all

/-- Typed arms in the immutable declaration frame. Formation of
each arm is a separate obligation under the *active* policy. -/
structure Plan (w : Elaboration.Frame) (s : Scope) (b : Source.Binding) where
  sig : Elaboration.Signature
  specification : Specification s (Source.name b) sig
  fresh : w.lookup (s.key (Source.name b)) = none
  elt : Ty sig.params.length
  pos : Focus elt sig.result
  split : Split s.visible b pos.index
  separate : Source.name b ≠ split.tl ∧
    ∀ arm ∈ split.rows, Source.name b ∉ Lem.Pattern.Linker.names s.visible arm.pat
  base : Term w.frag (one sig.result) sig.result
  step : Term w.frag ((one (.list elt)).push sig.result) (.arr elt (pos.stepType split.reuses))

/-- Extend the declaration frame by a closed definition. The abstract
model and the inline cache are not visible to declaration rules. -/
def extendFrame (v : Elaboration.Frame) (k : Elaboration.Key) (sch : Scheme)
    (u : Elaboration.Body v.frag sch) : Elaboration.Frame :=
  let pr : World := {
    frag := v.frag, data := v.data, lists := v.lists, lookup := v.lookup
    types := v.types, runtime := v.runtime, bodyAt := v.bodyAt, families := v.families
    model := fun [_] ty _ δ => (ty.body.denote δ).point }
  { (pr.extend k sch u).frame with Note := v.Note, notes := v.notes }

namespace Plan

variable {v : Elaboration.Frame} (a : Plan v s b)

/-- In the internal cons context the head is at index two, after
the recursive function and the original tail. -/
def atHead : Term v.frag ((stepCtx a.elt).push a.sig.result) (a.pos.stepType a.split.reuses) :=
  let ren := ((Directives.Inline.shift Fin.elim0 a.elt).push (.list a.elt)).push a.sig.result
  Directives.Inline.apply (Indreln.Binders.rename ren a.step) (.var 2)

def arms : Arms v.frag a.elt a.sig.result :=
  ⟨a.pos, bindSelf a.base, bindSelf (a.pos.restore a.split.reuses a.atHead)⟩

def nil : DeclPremise v.frag :=
  ⟨s.visible, a.sig.params, [Source.name b], one a.sig.result,
    (a.split.rhs a.split.base).val, a.sig.result, a.base⟩

def cons : DeclPremise v.frag :=
  ⟨s.visible, a.sig.params, [Source.name b, a.split.tl], (one (.list a.elt)).push a.sig.result,
    a.split.stepRhs.val, .arr a.elt (a.pos.stepType a.split.reuses), a.step⟩

def output (u : Elaboration.Body v.frag a.sig.scheme) : Elaboration.Frame :=
  extendFrame v (s.key (Source.name b)) a.sig.scheme u

end Plan

structure Origin (w : World) (s : Scope) (b : Source.Binding) extends Plan w.frame s b where
  baseChecked : DeclPremise.Lowered (w := w) toPlan.nil
  stepChecked : DeclPremise.Lowered (w := w) toPlan.cons

/-- In a scope with a pending declaration this reduces to equality
with its prescribed type. Otherwise the origin supplies the checked type. -/
theorem Origin.spec (o : Origin w s b) :
    (s.pending.lookup (Source.name b)).getD o.sig = o.sig := by
  cases h : s.pending.lookup (Source.name b) with
  | none => rfl
  | some t => exact (o.specification.pending h).symm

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
