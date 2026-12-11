module

public import Silmaril.Logic.Lem.Elaboration.Resolve.Defs
public import Silmaril.Logic.Lem.Sugar.Sets.Head

/-! # Type constraints for restricted Lem quantifiers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

inductive Restriction where
  | list | set

namespace Restriction

def domain {n} : Restriction → Ty n → Ty n
  | .list => Ty.list
  | .set => Sugar.Sets.ty

/-- Both polarities require a Boolean predicate over the elements of
the domain. This type alone gives neither quantifier a meaning. -/
def scheme (k : Restriction) : Scheme :=
  ⟨1, .arr (k.domain (.param 0)) (.arr (.arr (.param 0) .bool) .bool)⟩

/-- The domain sees the old scope. Only the predicate gains a local. -/
def hint {F : Fragment} {d} (k : Restriction) (c : F.Const k.scheme)
    (xs : Inference.Expr F d) (p : Inference.Expr F (d+1)) : Inference.Expr F d :=
  .app (.app (.global c) xs) (.lam p)

/-- Only simple unannotated variables introduce fresh unknowns.
Constructor patterns and type annotations require other checks. -/
def read (ns : Namespace) (b : Surface.Binder Surface.Expr) :
    Option (Restriction × Surface.Name × Surface.Expr) := do
  let (k, pat, xs) ← match b with
    | .name _ => none
    | .list p xs => some (Restriction.list, p, xs)
    | .set p xs => do
      guard (ns.typeAt ["set"] = some Sugar.Sets.head)
      pure (Restriction.set, p, xs)
  let (x, none) ← simple pat | none
  guard (ns.constructorAt [x.val]).isNone
  return (k, x, xs)

namespace PairImage

/-- A generator extends the lexical scope with the two components of
one pair. Its continuation and result have the same set type. -/
def scheme : Scheme :=
  let a := Ty.param (0 : Fin 3)
  let b := Ty.param (1 : Fin 3)
  let s := Sugar.Sets.ty (Ty.param (2 : Fin 3))
  ⟨3, .arr (Sugar.Sets.ty (.prod a b)) (.arr (.arr a (.arr b s)) s)⟩

def result : Scheme :=
  ⟨1, .arr .bool (.arr (.param 0) (Sugar.Sets.ty (.param 0)))⟩

/-- Both symbols are constraints in the inference fragment only. -/
structure Ops (F : Fragment) where
  bind : F.Const scheme
  finish : F.Const result

structure Generator where
  first : String
  second : String
  domain : Surface.Expr

/-- Require explicit set restrictions by pairs of unannotated variables.
Reject repeated bindings, but allow shadowing of outer parameters. -/
def read (ns : Namespace) (bs : List (Surface.Binder Surface.Expr)) : Option (List Generator) := do
  guard (!bs.isEmpty && ns.typeAt ["set"] == some Sugar.Sets.head)
  let gs ← bs.mapM fun b => do
    let .set p xs := b | none
    let .tuple [a, b] := p.val | none
    let (x, none) ← simple a | none
    let (y, none) ← simple b | none
    guard ((ns.constructorAt [x.val]).isNone && (ns.constructorAt [y.val]).isNone)
    return Generator.mk x.val y.val xs
  guard (gs.flatMap fun g => [g.first, g.second]).Nodup
  return gs

abbrev Child (F : Fragment) := (ls : List String) → Surface.Expr → Option (Inference.Expr F ls.length)

/-- A domain sees only the outer scope and earlier generators. The
predicate and the projection see every binding, newest first. -/
def tree {F : Fragment} (op : Ops F) (child : Child F) (pred elem : Surface.Expr)
    (ls : List String) : List Generator → Option (Inference.Expr F ls.length)
  | [] => do
    return .app (.app (.global op.finish) (← child ls pred)) (← child ls elem)
  | g :: gs => do
    let xs ← child ls g.domain
    let body ← tree op child pred elem (g.second :: g.first :: ls) gs
    return .app (.app (.global op.bind) xs) (.lam (.lam body))

/-- A reconstruction of the inference syntax of a child at a fixed type. -/
abbrev Reconstructs {F : Fragment} {d n} (Γ : Ctx n d)
    (r : Option (Inference.Expr F d)) (a : Ty n) : Prop :=
  ∃ l, r = some (Inference.forget l) ∧ HasType F Γ l a

/-- Independent typing of an ordered sequence of generators. The
predicate is Boolean, and the element determines the output type. -/
inductive Typing {F : Fragment} {n} (child : Child F) (pred elem : Surface.Expr) :
    (ls : List String) → Ctx n ls.length → List Generator → Ty n → Prop where
  | done {ls Γ v} :
      Reconstructs Γ (child ls pred) .bool → Reconstructs Γ (child ls elem) v →
      Typing child pred elem ls Γ [] (Sugar.Sets.ty v)
  | step {ls Γ g gs a b v} :
      Reconstructs Γ (child ls g.domain) (Sugar.Sets.ty (.prod a b)) →
      Typing child pred elem (g.second :: g.first :: ls) ((Γ.push a).push b) gs (Sugar.Sets.ty v) →
      Typing child pred elem ls Γ (g :: gs) (Sugar.Sets.ty v)

end PairImage
end Restriction
end Silmaril.Logic.Lem.Elaboration
