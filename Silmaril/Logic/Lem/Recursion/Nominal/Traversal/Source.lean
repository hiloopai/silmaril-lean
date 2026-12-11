module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Defs
public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Source
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Recursive calls inside a scoped list traversal -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal
open Surface Elaboration
open Ranked.Accumulator (grouped)
open Datatype.Adapter (ctorKey)

/-- A variable pattern must not resolve to a nullary constructor. -/
def binder (ns : Namespace) (p : Surface.Pattern) : Option String := do
  let (x, none) ← simple p | none
  guard (ns.constructorAt [x.val]).isNone
  return x.val

def localName (e : Expr) : Option String :=
  match grouped e.val with
  | .ident ⟨x, []⟩ => some x.val
  | _ => none

/-- Read a complete spine of local variables, with arguments innermost last. -/
def calls (e : Expr) (f : String) : List String → Bool
  | [] => localName e == some f
  | x :: xs => match grouped e.val with
    | .app g y => localName y == some x && calls g f xs
    | _ => false

/-- A child alone or the second component of a labeled child. -/
def childBinders (ns : Namespace) (paired : Bool) (p : Surface.Pattern) :
    Option (String × List String) := do
  if paired then
    let .tuple [a, b] := p.val | none
    return (← binder ns b, [← binder ns a])
  else return (← binder ns p, [])

/-- The list, recursive function and forwarded parameters are all
locals. The traversal itself is a free global in this very arm. -/
inductive Visits (ns : Namespace) (paired : Bool) (f xs : String) (args outer : List String) :
    ExprNode → Prop where
  | mk {i j path pred input loc pat rhs child labels} :
    ns.Resolves (components path) All.key →
    path.root.val ∉ (f :: xs :: args ++ outer) →
    localName input = some xs →
    grouped pred.val = .lambda [pat] ⟨loc, rhs⟩ →
    childBinders ns paired pat = some (child, labels) →
    (child :: labels ++ f :: xs :: args ++ outer).Nodup →
    calls ⟨loc, rhs⟩ f (args.reverse ++ [child]) = true →
    Visits ns paired f xs args outer (.app ⟨i, .app ⟨j, .ident path⟩ pred⟩ input)

def visit? (ns : Namespace) (paired : Bool) (f xs : String) (args outer : List String) :
    (e : ExprNode) → Option (PLift (Visits ns paired f xs args outer e))
  | .app ⟨_, .app ⟨_, .ident path⟩ pred⟩ input => do
    let k ← (ns.resolve path.root.span (components path)).toOption
    match lam : grouped pred.val with
    | .lambda [pat] ⟨loc, rhs⟩ =>
      match binds : childBinders ns paired pat with
      | some (child, labels) =>
        if ok : k.val = All.key ∧ path.root.val ∉ (f :: xs :: args ++ outer) ∧
            localName input = some xs ∧ (child :: labels ++ f :: xs :: args ++ outer).Nodup ∧
            calls ⟨loc, rhs⟩ f (args.reverse ++ [child]) then
          return ⟨.mk (ok.1 ▸ k.property) ok.2.1 ok.2.2.1 lam binds ok.2.2.2.1 ok.2.2.2.2⟩
        else none
      | _ => none
    | _ => none
  | _ => none

/-- Two exhaustive unary constructors. No annotations, constraints
or other clauses may be discarded. -/
inductive Site (t : Target) (s : Scope) (a : Tree) : String → DeclNode → Prop where
  | mk {ts fn p q i e j leaf v r k node u b parent x test xs} :
    selected t ts = true → s.available fn.val = true → s.visible.values.lookup fn.val = none →
    binder s.visible p = some parent → binder s.visible q = some x → localName e = some parent →
    ctorKey s.visible leaf = some (a.path ++ [a.leaf]) → binder s.visible v = some test →
    [test, fn.val, parent, x].Nodup → calls r test [x] = true →
    ctorKey s.visible node = some (a.path ++ [a.node]) → binder s.visible u = some xs →
    Visits s.visible true fn.val xs [x] [parent] (grouped b.val) →
    Site t s a fn.val (.value (.recursive ts [⟨.function fn [p, q], none,
      ⟨i, .cases (some e) [(⟨j, .app leaf [v]⟩, r), (⟨k, .app node [u]⟩, b)]⟩⟩]))

def site? (t : Target) (s : Scope) (a : Tree) :
    (d : DeclNode) → Option {name // Site t s a name d}
  | .value (.recursive ts [⟨.function fn [p, q], none,
      ⟨_, .cases (some e) [(⟨_, .app leaf [v]⟩, r), (⟨_, .app node [u]⟩, b)]⟩⟩]) => do
    let parent ← (binder s.visible p).attach
    let x ← (binder s.visible q).attach
    let test ← (binder s.visible v).attach
    let xs ← (binder s.visible u).attach
    if ok : selected t ts ∧ s.available fn.val ∧ s.visible.values.lookup fn.val = none ∧
        localName e = some parent.val ∧ ctorKey s.visible leaf = some (a.path ++ [a.leaf]) ∧
        [test.val, fn.val, parent.val, x.val].Nodup ∧ calls r test.val [x.val] ∧
        ctorKey s.visible node = some (a.path ++ [a.node]) then
      let ⟨visit⟩ ← visit? s.visible true fn.val xs.val [x.val] [parent.val] (grouped b.val)
      return ⟨fn.val, by
        obtain ⟨sel, avail, free, scrut, l, uniq, call, n⟩ := ok
        exact .mk sel avail free parent.property x.property scrut l test.property uniq call n xs.property visit⟩
    else none
  | _ => none

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal
