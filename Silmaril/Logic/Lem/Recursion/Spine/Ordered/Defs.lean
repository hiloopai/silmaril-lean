module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Source
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Guarded.Defs
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Fallback

/-! # Checked templates and equations for ordered structural clauses -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered
open Core
open Elaboration (Scope DeclPremise)

variable {v : Elaboration.Frame} {s : Scope} {src : Source.Binding} {ps : List String} {a b r t : Ty ps.length}

/-- A template contains the checked terms, not an interpreter or
assumptions on the value of a recursive symbol. -/
inductive Template (v : Elaboration.Frame) (s : Scope) (src : Source.Binding) (ps : List String) :
    Ty ps.length → Ty ps.length → Type where
  | whole {a t : Ty ps.length} (pos : Focus a t) (rhs : Surface.Expr)
      (shape : ∃ f, Elaboration.bindingRhs src = some (f, rhs)) (u : Term v.frag (one t) t) :
      Template v s src ps a t
  | fallback {a t : Ty ps.length} (pos : Focus a t) (first : pos.index = 0) (shape : Fallback s src)
      (z : Term v.frag (one t) t) (c : Term v.frag (rowCtx a t) (.arr a t)) : Template v s src ps a t
  | pair {a b r : Ty ps.length} (d : PairShape s src) (z w : Term v.frag (one (binary a b r)) (binary a b r))
      (c : Term v.frag (rowCtx a (binary a b r)) (.arr a (branch b (binary a b r))))
      (shared : d.empty? = none → z = w) : Template v s src ps a (binary a b r)
  | matrix {a b t : Ty ps.length} (left : Focus a t) (right : Focus b t) (d : MatrixShape s src left.index right.index)
      (nn nc cn : Term v.frag (one t) t)
      (cc : Term v.frag (rowCtx a t) (.arr a (branch b t))) (shared : d.shared → nn = nc) : Template v s src ps a t
  | boundary {a b t : Ty ps.length} (rows : Boundary.Rows v s src ps a b t)
      (q : Boundary.Checked v.lists rows.left rows.inner) : Template v s src ps a t
  | guarded {a t : Ty ps.length} (rows : Guarded.Rows v s src ps a t) : Template v s src ps a t
  | qualified {a u : Ty ps.length} {slot : Qualified.Slot v s src ps u} (rows : Qualified.Clauses slot a) :
      Template v s src ps a slot.type
  | nested {a r : Ty ps.length} (d : NestedShape s src)
      (z : Term v.frag (one (unary a r)) (unary a r)) (u : Term v.frag (one (unary a r)) (.arr a (unary a r)))
      (c : Long v a (unary a r)) : Template v s src ps a (unary a r)

def Template.arms : {a t : Ty ps.length} → Template v s src ps a t → Arms v.frag a t
  | _, _, .whole pos _ _ u => constant pos u
  | _, _, .fallback pos _ _ z c => ⟨pos, bindSelf z, supply c⟩
  | _, _, .pair _ z w c _ => paired v.data v.lists z w c
  | _, _, .matrix l r _ nn nc cn cc _ => Ordered.matrix v.data v.lists l r nn nc cn cc
  | _, _, .qualified rows => rows.arms
  | _, _, .guarded rows => rows.arms
  | _, _, .boundary rows q => rows.arms q
  | _, _, .nested _ z u c => Ordered.nested v.data v.lists z u c.reduced

/-- Equations sent to a target can retain the unreduced constructor
application and all of its original arguments. -/
def Template.original : {a t : Ty ps.length} → Template v s src ps a t → Arms v.frag a t
  | a, _, .nested _ z u c => Ordered.nested v.data v.lists z u (Indreln.Binders.rename (insertTail a _) c.source)
  | _, _, .boundary rows _ => rows.original
  | _, _, k => k.arms

def Template.Laws {I : TypeModel} : {a t : Ty ps.length} → Template v s src ps a t → Model v.frag → Prop
  | _, _, .nested _ _ _ c, M => Constructor c.op.sym M
  | _, _, _, _ => True

theorem Template.runtime_laws (k : Template v s src ps a t) : @Template.Laws _ _ _ _ v.types _ _ k v.runtime := by
  cases k with
  | whole | fallback | pair | matrix | qualified | boundary | guarded => trivial
  | nested _ _ _ c => exact c.op.law

def Template.premises : {a t : Ty ps.length} → Template v s src ps a t → List (DeclPremise v.frag)
  | a, t, .fallback _ _ p z c =>
    [⟨s.visible, ps, [Source.name src], one t, p.empty.val, t, z⟩,
     ⟨s.visible, ps, [Source.name src, p.tail], rowCtx a t, p.nonempty.val, .arr a t, c⟩]
  | _, t, .whole _ e _ u => [⟨s.visible, ps, [Source.name src], one t, e.val, t, u⟩]
  | a, _, .pair d z w c _ =>
    let rest (e : Surface.Expr) u : DeclPremise v.frag :=
      ⟨s.visible, ps, [Source.name src], one _, (d.rhs e).val, _, u⟩
    ⟨s.visible, ps, [Source.name src, d.tl], rowCtx a _, d.step.val, _, c⟩ ::
      (d.empty?.toList.map fun e => rest e z) ++ [rest d.other w]
  | a, t, .matrix _ _ d nn nc cn cc _ =>
    let row (e : Surface.Expr) u : DeclPremise v.frag :=
      ⟨s.visible, ps, [Source.name src], one t, (d.rhs e).val, t, u⟩
    [row d.nn nn, row d.nc nc, row d.cn cn, ⟨s.visible, ps, [Source.name src, d.tl], rowCtx a t, d.step.val, _, cc⟩]
  | _, _, .qualified rows => rows.premises
  | _, _, .guarded rows => rows.premises
  | _, _, .boundary rows _ => rows.premises
  | a, _, .nested d z u c =>
    [⟨s.visible, ps, [Source.name src], one _, d.short.val, _, u⟩,
     ⟨s.visible, ps, d.locals, longCtx a _, (d.rhs d.more).val, _, c.source⟩,
     ⟨s.visible, ps, [Source.name src], one _, (d.rhs d.empty).val, _, z⟩]

/-- Equations of the original checked rows in their source order.
This definition makes no reference to folds or termination checking. -/
def Template.Equations {I : TypeModel} : {a t : Ty ps.length} → Template v s src ps a t →
    Model (v.frag.sum (decl t)) → Prop
  | a, _, .fallback pos _ _ z c, N => ∀ δ xs,
    let f := N _ (.inr .fresh) δ
    pos.At xs f (match xs with
      | x :: xt => c.eval (N.reduct Hom.left) δ (((emptyEnv δ).push (a := .list a) xt).push f) x
      | [] => z.eval (N.reduct Hom.left) δ ((emptyEnv δ).push f))
  | _, _, .whole _ _ _ u, N => ∀ δ, let f := N _ (.inr .fresh) δ
      f = u.eval (N.reduct Hom.left) δ ((emptyEnv δ).push f)
  | _, _, .pair _ z w c _, N => ∀ δ xs ys,
      N _ (.inr .fresh) δ xs ys = pairValue N δ z w c xs ys
  | _, _, .matrix l r _ nn nc cn cc _, N => ∀ δ xs,
      l.At xs (N _ (.inr .fresh) δ) (r.diagonal (matrixValue N δ nn nc cn cc xs))
  | _, _, .qualified rows, N => rows.Equations N
  | _, _, .guarded rows, N => rows.Equations N
  | _, _, .boundary rows _, N => rows.Equations N
  | _, _, .nested _ z u c, N => ∀ δ xs, N _ (.inr .fresh) δ xs = nestedValue N δ z u c.source xs

def Template.note? : {a t : Ty ps.length} → Template v s src ps a t → Option v.Note
  | _, _, .qualified (slot := slot) _ => some slot.mark
  | _, _, _ => none

/-- Qualified interfaces check tuple grouping on the source type.
The private dictionary is never a source tuple. -/
inductive Authorized : {a t : Ty ps.length} → Template v s src ps a t → Prop where
  | plain {a t : Ty ps.length} {code : Template v s src ps a t} :
      Specification s (Source.name src) ⟨ps, t⟩ → Authorized code
  | qualified {a u : Ty ps.length} {slot : Qualified.Slot v s src ps u} (rows : Qualified.Clauses slot a) :
      Authorized (.qualified rows)

theorem Authorized.pending {k : Template v s src ps a t} {sig} (ok : Authorized k)
    (h : s.pending.lookup (Source.name src) = some sig) : Elaboration.Signature.mk ps t = sig := by
  cases ok with
  | plain cert => exact cert.pending h
  | @qualified u slot rows => exact slot.basis.pending h

structure Plan (v : Elaboration.Frame) (s : Scope) (src : Source.Binding) where
  sig : Elaboration.Signature
  fresh : v.lookup (s.key (Source.name src)) = none
  elt : Ty sig.params.length
  code : Template v s src sig.params elt sig.result
  specification : Authorized code

def Plan.publication (o : Plan v s src) : Elaboration.Publication :=
  if o.code.note?.isSome then Qualified.publication s src else {values := [Source.name src]}

def Plan.output (o : Plan v s src) (u : Elaboration.Body v.frag o.sig.scheme) :=
  let out := extendFrame v (s.key (Source.name src)) o.sig.scheme u
  { out with notes := o.code.note?.toList ++ v.notes }

def Step (t : Surface.Target) (v : Elaboration.Frame) (s : Scope) (d : Surface.Decl) (p : Elaboration.Publication)
    (after : Elaboration.Frame) (cs : List (DeclPremise v.frag)) : Prop :=
  ∃ ts src, ∃ (o : Plan v s src) (u : Elaboration.Body v.frag o.sig.scheme),
    d.val = .value (.recursive ts [src]) ∧ Elaboration.selected t ts = true ∧ p = o.publication ∧
    cs = o.code.premises ∧ Nonempty (Compiled o.code.arms) ∧
    o.code.arms.Implements v.data v.lists u ∧ after = o.output u

def Declares (t : Surface.Target) (w : Elaboration.World) (s : Scope)
    (d : Surface.Decl) (p : Elaboration.Publication) (after : Elaboration.Frame) : Prop :=
  ∃ cs, Step t w.frame s d p after cs ∧ ∀ c ∈ cs, c.Lowered (w := w)

end Silmaril.Logic.Lem.Recursion.Spine.Ordered
