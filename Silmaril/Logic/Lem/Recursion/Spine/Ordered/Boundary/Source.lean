module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Shape
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Defs

/-! # Four disjoint constructor rows with binders on either side -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary
open Core
open Elaboration (Scope DeclPremise)

structure Names where
  head : Surface.Pattern
  tail : Surface.Pattern
  name : String
  named : param tail = some name

def Names.binders (x : Names) := [x.head, x.tail]

def column : Option Names → Surface.PatternNode
  | none => .list []
  | some x => .cons x.head x.tail

def Pair (s : Scope) (fn : String) (args : List Surface.Pattern) (p : Surface.Pattern)
    (l r : Option Names) : Prop :=
  ∃ x y, p.val = .tuple [x, y] ∧ x.val = column l ∧ y.val = column r ∧
    Binders s fn (args ++ l.toList.flatMap Names.binders ++ r.toList.flatMap Names.binders)

structure Shape (s : Scope) (src : Source.Binding) (li ri : Nat) where
  args : List Surface.Pattern
  x : Names
  y : Names
  u : Names
  v : Names
  nn : Surface.Expr
  cn : Surface.Expr
  nc : Surface.Expr
  cc : Surface.Expr
  head : ∃ f, src.head = .function f args
  tree : ∃ e i j l r p q k m,
    src.body.val = .cases (some e) [(p, nn), (q, cn), (k, nc), (m, cc)] ∧
    e.val = .tuple [i, j] ∧ ident i = some l ∧ ident j = some r ∧
    args[li]?.bind param = some l ∧ args[ri]?.bind param = some r ∧ li ≠ ri ∧
    Pair s (Source.name src) args p none none ∧ Pair s (Source.name src) args q (some x) none ∧
    Pair s (Source.name src) args k none (some y) ∧ Pair s (Source.name src) args m (some u) (some v)

variable {v : Elaboration.Frame} {s : Scope} {src : Source.Binding} {ps : List String}
  {a b t : Ty ps.length}

def Shape.rhs {li ri} (d : Shape s src li ri) (extra : List Surface.Pattern) (u : Surface.Expr) :=
  Elaboration.curry (extra ++ d.args) (Elaboration.annotate src.annotation u)

structure Rows (v : Elaboration.Frame) (s : Scope) (src : Source.Binding) (ps : List String)
    (a b t : Ty ps.length) where
  left : Focus a t
  right : Focus b t
  shape : Shape s src left.index right.index
  nn : Term v.frag (one t) t
  cn : Term v.frag (rowCtx a t) (.arr a t)
  nc : Term v.frag (rowCtx b t) (.arr b t)
  cc : Term v.frag (rowCtx a t) (.arr a (branch b t))

variable (k : Rows v s src ps a b t)

def Rows.premises : List (DeclPremise v.frag) :=
  let d := k.shape
  let fn := Source.name src
  [⟨s.visible, ps, [fn], one t, (d.rhs [] d.nn).val, _, k.nn⟩,
   ⟨s.visible, ps, [fn, d.x.name], rowCtx a t, (d.rhs [d.x.head] d.cn).val, _, k.cn⟩,
   ⟨s.visible, ps, [fn, d.y.name], rowCtx b t, (d.rhs [d.y.head] d.nc).val, _, k.nc⟩,
   ⟨s.visible, ps, [fn, d.u.name], rowCtx a t, (d.rhs [d.u.head, d.v.head, d.v.tail] d.cc).val, _, k.cc⟩]

def Rows.inner : Arms v.frag b t := ⟨k.right, bindSelf k.nn, supply k.nc⟩

def Rows.original : Arms v.frag a t :=
  ⟨k.left, dispatch v.data v.lists k.inner,
    dispatchAt (v.data.comp Hom.left) (v.lists.comp Hom.left) k.right (supply k.cn) (supply k.cc)⟩

/-- Only the nil arm changes. Left-tail calls can take arbitrary right
arguments. The outer fold will check both of its cons rows. -/
def Rows.arms (q : Checked v.lists k.left k.inner) : Arms v.frag a t :=
  {k.original with nil := (q.fold.body v.data v.lists).map Hom.left}

def Rows.value {I : TypeModel} (N : Model (v.frag.sum (decl t))) (δ : TyEnv ps.length) :
    List (Val δ a) → List (Val δ b) → Val δ t :=
  let f := N _ (.inr .fresh) δ
  let M := N.reduct Hom.left
  fun xs ys => match xs, ys with
    | [], [] => k.nn.eval M δ ((emptyEnv δ).push f)
    | x :: xt, [] => k.cn.eval M δ (((emptyEnv δ).push (a := .list a) xt).push f) x
    | [], y :: yt => k.nc.eval M δ (((emptyEnv δ).push (a := .list b) yt).push f) y
    | x :: xt, y :: yt => k.cc.eval M δ (((emptyEnv δ).push (a := .list a) xt).push f) x y yt

def Rows.Equations {I : TypeModel} (N : Model (v.frag.sum (decl t))) : Prop :=
  ∀ δ xs, k.left.At xs (N _ (.inr .fresh) δ) (k.right.diagonal (k.value N δ xs))

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary
