module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Reconstruct

/-! # Source and formation rules for ordered structural clauses -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered
open Core
open Elaboration (Scope DeclPremise)

def param (p : Surface.Pattern) : Option String :=
  match Elaboration.simple p with
  | some (x, none) => some x.val
  | _ => none

def ident (e : Surface.Expr) : Option String :=
  match e.val with
  | .ident ⟨x, []⟩ => some x.val
  | _ => none

def Binders (s : Scope) (fn : String) (ps : List Surface.Pattern) : Prop :=
  (∀ p ∈ ps, (param p).isSome) ∧ (fn :: ps.filterMap param).Nodup ∧
    ∀ x ∈ ps.filterMap param, s.visible.constructorAt [x] = none

instance (s : Scope) (fn : String) (ps : List Surface.Pattern) : Decidable (Binders s fn ps) := by
  unfold Binders
  infer_instance

abbrev Rows := List (Surface.Pattern × Surface.Expr)

/-- These are the only exhaustive suffixes after two cons patterns.
In particular a wildcard before a more specific row is not reordered. -/
inductive Suffix : Rows → Option Surface.Expr → Surface.Expr → Prop where
  | any {w e} : w.val = .wild → Suffix [(w, e)] none e
  | nil {z u v w e f} : z.val = .tuple [u, v] → u.val = .list [] → v.val = .list [] →
      w.val = .wild → Suffix [(z, e), (w, f)] (some e) f

structure PairShape (s : Scope) (src : Source.Binding) where
  l : Surface.Pattern
  r : Surface.Pattern
  x : Surface.Pattern
  tl : String
  y : Surface.Pattern
  ys : Surface.Pattern
  both : Surface.Expr
  empty? : Option Surface.Expr
  other : Surface.Expr
  head : ∃ f, src.head = .function f [l, r]
  shape : ∃ e i j p q k xs more,
    src.body.val = .cases (some e) ((p, both) :: more) ∧
    e.val = .tuple [i, j] ∧ ident i = param l ∧ ident j = param r ∧
    p.val = .tuple [q, k] ∧ q.val = .cons x xs ∧ k.val = .cons y ys ∧
    param xs = some tl ∧ Binders s (Source.name src) [l, r, x, xs, y, ys] ∧ Suffix more empty? other

variable {v : Elaboration.Frame} {s : Scope} {src : Source.Binding} {ps : List String} {a b r t : Ty ps.length}

def PairShape.rhs (d : PairShape s src) (e : Surface.Expr) : Surface.Expr :=
  Elaboration.curry [d.l, d.r] (Elaboration.annotate src.annotation e)

def PairShape.step (d : PairShape s src) : Surface.Expr :=
  Elaboration.curry [d.x, d.y, d.ys, d.l, d.r] (Elaboration.annotate src.annotation d.both)

/-- A constructor test with no bindings. Parentheses around the
nonempty test occur in the original equality definition. -/
inductive Anonymous : Surface.Pattern → Bool → Prop where
  | nil {i} : Anonymous ⟨i, .list []⟩ false
  | cons {i j k} : Anonymous ⟨i, .cons ⟨j, .wild⟩ ⟨k, .wild⟩⟩ true
  | paren {i p c} : Anonymous p c → Anonymous ⟨i, .paren p⟩ c

def TestsPair (p : Surface.Pattern) (l r : Bool) : Prop :=
  ∃ x y, p.val = .tuple [x, y] ∧ Anonymous x l ∧ Anonymous y r

/-- The two columns refer to distinct named list parameters. The
three nonbinding rows and the row that binds both cons patterns
exhaust the four disjoint constructor pairs. -/
structure MatrixShape (s : Scope) (src : Source.Binding) (li ri : Nat) where
  args : List Surface.Pattern
  x : Surface.Pattern
  tl : String
  y : Surface.Pattern
  ys : Surface.Pattern
  nn : Surface.Expr
  nc : Surface.Expr
  cn : Surface.Expr
  cc : Surface.Expr
  head : ∃ f, src.head = .function f args
  columns : ∃ e i j l r p q k m,
    src.body.val = .cases (some e) [(p, nn), (q, nc), (k, cn), (m, cc)] ∧
    e.val = .tuple [i, j] ∧ ident i = some l ∧ ident j = some r ∧
    args[li]?.bind param = some l ∧ args[ri]?.bind param = some r ∧ li ≠ ri ∧
    TestsPair p false false ∧ TestsPair q false true ∧ TestsPair k true false ∧
    ∃ u v xs, m.val = .tuple [u, v] ∧ u.val = .cons x xs ∧ v.val = .cons y ys ∧
      param xs = some tl ∧ Binders s (Source.name src) (args ++ [x, xs, y, ys])

def MatrixShape.rhs {li ri} (d : MatrixShape s src li ri) (e : Surface.Expr) : Surface.Expr :=
  Elaboration.curry d.args (Elaboration.annotate src.annotation e)

def MatrixShape.step {li ri} (d : MatrixShape s src li ri) : Surface.Expr :=
  Elaboration.curry (d.x :: d.y :: d.ys :: d.args) (Elaboration.annotate src.annotation d.cc)

/-- Three disjoint rows. No name for the reconstructed tail enters the
source scopes. Binding a name once in each of two rows is harmless. -/
structure NestedShape (s : Scope) (src : Source.Binding) where
  l : Surface.Pattern
  head : Surface.Pattern
  x : String
  y : String
  tl : String
  single : Surface.Expr
  more : Surface.Expr
  empty : Surface.Expr
  shape : ∃ f e p q z i j k ys,
    src.head = .function f [l] ∧ src.body.val = .cases (some e) [(p, single), (q, more), (z, empty)] ∧
    ident e = param l ∧ p.val = .list [head] ∧ q.val = .cons i k ∧ k.val = .cons j ys ∧ z.val = .list [] ∧
    param i = some x ∧ param j = some y ∧ param ys = some tl ∧
    Binders s (Source.name src) [l, head] ∧ Binders s (Source.name src) [l, i, j, ys]

def NestedShape.rhs (d : NestedShape s src) (e : Surface.Expr) : Surface.Expr :=
  Elaboration.curry [d.l] (Elaboration.annotate src.annotation e)

def NestedShape.short (d : NestedShape s src) : Surface.Expr :=
  Elaboration.curry [d.head, d.l] (Elaboration.annotate src.annotation d.single)

def NestedShape.locals (d : NestedShape s src) := [d.tl, d.y, d.x, Source.name src]

/-- A template contains the checked terms, not an interpreter or
assumptions on the value of a recursive symbol. -/
inductive Template (v : Elaboration.Frame) (s : Scope) (src : Source.Binding) (ps : List String) :
    Ty ps.length → Ty ps.length → Type where
  | whole {a t : Ty ps.length} (pos : Focus a t) (rhs : Surface.Expr)
      (shape : ∃ f, Elaboration.bindingRhs src = some (f, rhs)) (u : Term v.frag (one t) t) :
      Template v s src ps a t
  | pair {a b r : Ty ps.length} (d : PairShape s src) (z w : Term v.frag (one (binary a b r)) (binary a b r))
      (c : Term v.frag (rowCtx a (binary a b r)) (.arr a (branch b (binary a b r))))
      (shared : d.empty? = none → z = w) : Template v s src ps a (binary a b r)
  | matrix {a b t : Ty ps.length} (left : Focus a t) (right : Focus b t) (d : MatrixShape s src left.index right.index)
      (nn nc cn : Term v.frag (one t) t)
      (cc : Term v.frag (rowCtx a t) (.arr a (branch b t))) : Template v s src ps a t
  | nested {a r : Ty ps.length} (d : NestedShape s src)
      (z : Term v.frag (one (unary a r)) (unary a r)) (u : Term v.frag (one (unary a r)) (.arr a (unary a r)))
      (c : Long v a (unary a r)) : Template v s src ps a (unary a r)

def Template.arms : {a t : Ty ps.length} → Template v s src ps a t → Arms v.frag a t
  | _, _, .whole pos _ _ u => constant pos u
  | _, _, .pair _ z w c _ => paired v.data v.lists z w c
  | _, _, .matrix l r _ nn nc cn cc => Ordered.matrix v.data v.lists l r nn nc cn cc
  | _, _, .nested _ z u c => Ordered.nested v.data v.lists z u c.reduced

/-- Equations sent to a target can retain the unreduced constructor
application and all of its original arguments. -/
def Template.original : {a t : Ty ps.length} → Template v s src ps a t → Arms v.frag a t
  | a, _, .nested _ z u c => Ordered.nested v.data v.lists z u (Indreln.Binders.rename (insertTail a _) c.source)
  | _, _, k => k.arms

def Template.Laws {I : TypeModel} : {a t : Ty ps.length} → Template v s src ps a t → Model v.frag → Prop
  | _, _, .nested _ _ _ c, M => Constructor c.op.sym M
  | _, _, _, _ => True

theorem Template.runtime_laws (k : Template v s src ps a t) : @Template.Laws _ _ _ _ v.types _ _ k v.runtime := by
  cases k with
  | whole | pair | matrix => trivial
  | nested _ _ _ c => exact c.op.law

def Template.premises : {a t : Ty ps.length} → Template v s src ps a t → List (DeclPremise v.frag)
  | _, t, .whole _ e _ u => [⟨s.visible, ps, [Source.name src], one t, e.val, t, u⟩]
  | a, _, .pair d z w c _ =>
    let rest (e : Surface.Expr) u : DeclPremise v.frag :=
      ⟨s.visible, ps, [Source.name src], one _, (d.rhs e).val, _, u⟩
    ⟨s.visible, ps, [Source.name src, d.tl], rowCtx a _, d.step.val, _, c⟩ ::
      (d.empty?.toList.map fun e => rest e z) ++ [rest d.other w]
  | a, t, .matrix _ _ d nn nc cn cc =>
    let row (e : Surface.Expr) u : DeclPremise v.frag :=
      ⟨s.visible, ps, [Source.name src], one t, (d.rhs e).val, t, u⟩
    [row d.nn nn, row d.nc nc, row d.cn cn, ⟨s.visible, ps, [Source.name src, d.tl], rowCtx a t, d.step.val, _, cc⟩]
  | a, _, .nested d z u c =>
    [⟨s.visible, ps, [Source.name src], one _, d.short.val, _, u⟩,
     ⟨s.visible, ps, d.locals, longCtx a _, (d.rhs d.more).val, _, c.source⟩,
     ⟨s.visible, ps, [Source.name src], one _, (d.rhs d.empty).val, _, z⟩]

/-- Equations of the original checked rows in their source order.
This definition makes no reference to folds or termination checking. -/
def Template.Equations {I : TypeModel} : {a t : Ty ps.length} → Template v s src ps a t →
    Model (v.frag.sum (decl t)) → Prop
  | _, _, .whole _ _ _ u, N => ∀ δ, let f := N _ (.inr .fresh) δ
      f = u.eval (N.reduct Hom.left) δ ((emptyEnv δ).push f)
  | _, _, .pair _ z w c _, N => ∀ δ xs ys,
      N _ (.inr .fresh) δ xs ys = pairValue N δ z w c xs ys
  | _, _, .matrix l r _ nn nc cn cc, N => ∀ δ xs,
      l.At xs (N _ (.inr .fresh) δ) (r.diagonal (matrixValue N δ nn nc cn cc xs))
  | _, _, .nested _ z u c, N => ∀ δ xs, N _ (.inr .fresh) δ xs = nestedValue N δ z u c.source xs

structure Plan (v : Elaboration.Frame) (s : Scope) (src : Source.Binding) where
  sig : Elaboration.Signature
  spec : s.pending.lookup (Source.name src) = some sig
  fresh : v.lookup (s.key (Source.name src)) = none
  visible : s.visible.values.lookup (Source.name src) = some (s.key (Source.name src))
  elt : Ty sig.params.length
  code : Template v s src sig.params elt sig.result

def Plan.output (o : Plan v s src) (u : Elaboration.Body v.frag o.sig.scheme) :=
  extendFrame v (s.key (Source.name src)) o.sig.scheme u

def Step (t : Surface.Target) (v : Elaboration.Frame) (s : Scope) (d : Surface.Decl) (p : Elaboration.Publication)
    (after : Elaboration.Frame) (cs : List (DeclPremise v.frag)) : Prop :=
  ∃ ts src, ∃ (o : Plan v s src) (u : Elaboration.Body v.frag o.sig.scheme),
    d.val = .value (.recursive ts [src]) ∧ Elaboration.selected t ts = true ∧ p = {values := [Source.name src]} ∧
    cs = o.code.premises ∧ Nonempty (Compiled o.code.arms) ∧
    o.code.arms.Implements v.data v.lists u ∧ after = o.output u

def Declares (t : Surface.Target) (w : Elaboration.World) (s : Scope)
    (d : Surface.Decl) (p : Elaboration.Publication) (after : Elaboration.Frame) : Prop :=
  ∃ cs, Step t w.frame s d p after cs ∧ ∀ c ∈ cs, c.Lowered (w := w)

end Silmaril.Logic.Lem.Recursion.Spine.Ordered
