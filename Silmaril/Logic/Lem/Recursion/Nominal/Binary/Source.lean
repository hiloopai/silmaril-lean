module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Defs
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Source

/-! # Two exhaustive arms combining the results of both recursive calls -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary
open Surface Elaboration
open Ranked.Accumulator (grouped)
open Traversal (binder localName calls)
open Datatype.Adapter (ctorKey Schema)

abbrev Tree.schema (a : Tree) : Schema := ⟨a.header, a.group⟩

/-- Names only propose the layout. Admission checks all field positions. -/
def tree? : Schema → Option Tree
  | ⟨⟨path, [name], 1, 0, old⟩, G⟩ =>
    match Datatype.Shape.shape G with
    | [.inl ([l, n], _)] => some ⟨path, name, l, n, old⟩
    | _ => none
  | _ => none

structure Clause where
  fn : String
  input : Option Surface.Ty
  result : Option Surface.Ty
  method : Path
  op : Path

/-- Retain the exact source operator and its left and right operands. -/
inductive Combines (f l r : String) : Path → ExprNode → Prop where
  | infixOp {x y op} : calls x f [l] → calls y f [r] → Combines f l r ⟨op, []⟩ (.binop x op y)
  | apply {i j x y op} : calls x f [l] → calls y f [r] →
    Combines f l r op (.app ⟨i, .app ⟨j, .ident op⟩ x⟩ y)

def combine? (f l r : String) : (e : ExprNode) → Option {op // Combines f l r op e}
  | .binop x op y => if h : calls x f [l] ∧ calls y f [r] then some ⟨⟨op, []⟩, .infixOp h.1 h.2⟩ else none
  | .app ⟨_, .app ⟨_, .ident op⟩ x⟩ y =>
    if h : calls x f [l] ∧ calls y f [r] then some ⟨op, .apply h.1 h.2⟩ else none
  | _ => none

inductive Site (t : Target) (ns : Namespace) (a : Tree) : DeclNode → Clause → Prop where
  | mk {ts fn p u arg out s e i c v j h rhs k d l r body x y z m op} :
    selected t ts → simple p = some (u, arg) → ns.constructorAt [u.val] = none → localName e = some u.val →
    ctorKey ns c = some (a.path ++ [a.leaf]) → binder ns v = some x →
    [m.root.val, x, fn.val, u.val].Nodup → localName rhs = some x →
    ctorKey ns d = some (a.path ++ [a.node]) → binder ns l = some y → binder ns r = some z →
    [op.root.val, y, z, fn.val, u.val].Nodup → Combines fn.val y z op (grouped body.val) →
    Site t ns a (.value (.recursive ts [⟨.function fn [p], out,
      ⟨s, .cases (some e) [(⟨i, .app c [v]⟩, ⟨j, .app ⟨h, .ident m⟩ rhs⟩), (⟨k, .app d [l,r]⟩, body)]⟩⟩]))
      ⟨fn.val, arg, out, m, op⟩

def site? (t : Target) (ns : Namespace) (a : Tree) : (d : DeclNode) → Option {c // Site t ns a d c}
  | .value (.recursive ts [⟨.function fn [p], out, ⟨_, .cases (some e)
      [(⟨_, .app c [v]⟩, ⟨_, .app ⟨_, .ident m⟩ rhs⟩), (⟨_, .app d [l,r]⟩, body)]⟩⟩]) => do
    let ⟨(u, arg), hu⟩ ← (simple p).attach
    let ⟨x, hx⟩ ← (binder ns v).attach
    let ⟨y, hy⟩ ← (binder ns l).attach
    let ⟨z, hz⟩ ← (binder ns r).attach
    let ⟨op, ho⟩ ← combine? fn.val y z (grouped body.val)
    if ok : selected t ts ∧ ns.constructorAt [u.val] = none ∧ localName e = some u.val ∧
        ctorKey ns c = some (a.path ++ [a.leaf]) ∧ [m.root.val, x, fn.val, u.val].Nodup ∧ localName rhs = some x ∧
        ctorKey ns d = some (a.path ++ [a.node]) ∧ [op.root.val, y, z, fn.val, u.val].Nodup then
      return ⟨⟨fn.val, arg, out, m, op⟩, by
        obtain ⟨ht, hp, he, hc, hm, ha, hd, hn⟩ := ok
        exact .mk ht hu hp he hc hx hm ha hd hy hz hn ho⟩
    else none
  | _ => none

variable (P : Datatype.Adapter.Prepared)

structure Layout (t : Target) (s : Scope) (d : DeclNode) where
  tree : Tree
  clause : Clause
  site : Site t s.visible tree d clause
  different : tree.leaf ≠ tree.node
  registered : ∃ g ∈ P.families, g.schema = tree.schema

def layout? (t : Target) (s : Scope) (d : DeclNode) : Option (Layout P t s d) := do
  let .value (.recursive _ [⟨.function _ [_], _,
    ⟨_, .cases (some _) [(⟨_, .app path [_]⟩, _), (⟨_, .app _ [_,_]⟩, _)]⟩⟩]) := d | none
  let k ← ctorKey s.visible path
  P.families.attach.findSome? fun g => do
    guard (g.val.schema.header.modulePath == k.dropLast)
    let a ← tree? g.val.schema
    let x ← site? t s.visible a d
    letI : DecidableEq Schema := Schema.layoutEq
    if ok : g.val.schema = a.schema ∧ a.leaf ≠ a.node then
      return ⟨a, x.val, x.property, ok.2, g.val, g.property, ok.1⟩
    else none

theorem Layout.realizes {t s d} (x : Layout P t s d) : x.tree.group.Realizes P.types := by
  obtain ⟨g, mem, e⟩ := x.registered
  exact (congrArg (fun z : Schema => z.group.Realizes P.types) e).mp (P.realizes g mem)

end Silmaril.Logic.Lem.Recursion.Nominal.Binary
