module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Reconstruct

/-! # Source and formation rules for ordered structural clauses -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered
open Core
open Elaboration (Scope)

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

variable {s : Scope} {src : Source.Binding}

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

/-- The first two cells of the matrix can have a single source.
A wildcard on the right of an empty left list binds nothing. -/
inductive Opening : Rows → Surface.Expr → Surface.Expr → Bool → Prop where
  | separate {p q nn nc} : TestsPair p false false → TestsPair q false true →
      Opening [(p, nn), (q, nc)] nn nc false
  | shared {p x y nn} : p.val = .tuple [x, y] → Anonymous x false → y.val = .wild →
      Opening [(p, nn)] nn nn true

/-- The two columns refer to distinct named list parameters. The
nonbinding rows and the row that binds both cons patterns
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
  shared : Bool
  head : ∃ f, src.head = .function f args
  columns : ∃ e i j l r pre k m,
    src.body.val = .cases (some e) (pre ++ [(k, cn), (m, cc)]) ∧
    e.val = .tuple [i, j] ∧ ident i = some l ∧ ident j = some r ∧
    args[li]?.bind param = some l ∧ args[ri]?.bind param = some r ∧ li ≠ ri ∧
    Opening pre nn nc shared ∧ TestsPair k true false ∧
    ∃ u v xs, m.val = .tuple [u, v] ∧ u.val = .cons x xs ∧ v.val = .cons y ys ∧
      param xs = some tl ∧ Binders s (Source.name src) (args ++ [x, xs, y, ys])

theorem Opening.same {pre nn nc} (h : Opening pre nn nc true) : nn = nc := by cases h; rfl

theorem MatrixShape.same {li ri} (d : MatrixShape s src li ri) (h : d.shared) : d.nn = d.nc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := d.columns
  exact (h ▸ rows : Opening _ _ _ true).same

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

end Silmaril.Logic.Lem.Recursion.Spine.Ordered
