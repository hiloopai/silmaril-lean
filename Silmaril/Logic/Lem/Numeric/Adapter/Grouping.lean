module

public import Silmaril.Logic.Lem.Classes.Adapter.Keys
public import Silmaril.Logic.Lem.Numeric.Adapter.Check

/-! # Original operand keys under sized vector heads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (World Namespace Check reject)
open Core (Ctx)
open Classes.Adapter (Domains)
open Elaboration.Shape (Locals Grouping Judgment pack)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}

/-- The shared reader handles ordinary operands. In a vector literal
every element must have the same key. A slice preserves that key. -/
inductive Group (w : World) (ns : Namespace) (ps ls : List String) (Γ : Core.Ctx ps.length ls.length)
    (δ : Locals Γ) : Surface.ExprNode → Core.Ty ps.length → Prop where
  | shared {e a} : Grouping w ns ps ls Γ δ e a → Group w ns ps ls Γ δ e a
  | paren {x a} : Group w ns ps ls Γ δ x.val a → Group w ns ps ls Γ δ (.paren x) a
  | block {x a} : Group w ns ps ls Γ δ x.val a → Group w ns ps ls Γ δ (.block x) a
  | vector {xs : List Surface.Expr} {a} : 0 < xs.length →
      (∀ i, Group w ns ps ls Γ δ (xs.get i).val a) →
      Group w ns ps ls Γ δ (.vector xs) (Vector.vec a xs.length)
  | index {x first a n lo} : Group w ns ps ls Γ δ x.val (Vector.vec a n) →
      ClosedSize first lo → lo < n → Group w ns ps ls Γ δ (.access x first none) a
  | slice {x first last a n lo hi} : Group w ns ps ls Γ δ x.val (Vector.vec a n) →
      ClosedSize first lo → ClosedSize last hi → lo ≤ hi → hi ≤ n →
      Group w ns ps ls Γ δ (.access x first (some last)) (Vector.vec a (hi-lo))

def groups (w : World) (ns : Namespace) (ps ls : List String) (Γ : Core.Ctx ps.length ls.length) :
    Judgment Γ := fun δ e _ x => Group w ns ps ls Γ δ e x.val

def vectorParts {n} : Core.Ty n → Option (Core.Ty n × Nat)
  | .named c ws ts =>
    if h : vectorHead = c then some (ts (h ▸ (0 : Fin 1)), ws (h ▸ (0 : Fin 1))) else none
  | _ => none

/-- Only a width proposal. The recursive key and the bounds below
are checked against the original operand and the requested carrier. -/
def vectorWidth (w : World) (ns : Namespace) (ps ls : List String) (Γ : Core.Ctx ps.length ls.length) :
    Nat → Surface.ExprNode → Option Nat
  | 0, _ => none
  | _+1, .vector xs => some xs.length
  | k+1, .paren x | k+1, .block x => vectorWidth w ns ps ls Γ k x.val
  | _+1, .access _ l (some h) => do return (← (closedSize h).toOption).val - (← (closedSize l).toOption).val
  | k+1, e => do return (← vectorParts (← Elaboration.Shape.headType w ns ps ls Γ k e)).2

def readGroup (w : World) (ns : Namespace) (ps ls : List String) (Γ : Core.Ctx ps.length ls.length)
    (δ : Locals Γ) : Nat → (e : Surface.ExprNode) → (a : Core.Ty ps.length) →
    Option {x : TupleShape.Key a // Group w ns ps ls Γ δ e x.val}
  | 0, _, _ => none
  | k+1, e, a =>
    if h : TupleShape.clear a then some ⟨TupleShape.ofClear a h, .shared (.clear h)⟩ else
    let go := readGroup w ns ps ls Γ δ k
    match e with
    | .paren x => (go x.val a).map fun y => ⟨y.val, .paren y.property⟩
    | .block x => (go x.val a).map fun y => ⟨y.val, .block y.property⟩
    | .vector xs => do
      let (b, _) ← vectorParts a
      if h : 0 < xs.length then
        let ks ← Classes.collect fun i : Fin xs.length => go (xs.get i).val b
        let x := (ks ⟨0,h⟩).val.val
        if agree : ∀ i, (ks i).val.val = x then
          pack a _ (Group.vector h fun i => agree i ▸ (ks i).property)
        else none
      else none
    | .access x first last => do
      let n ← vectorWidth w ns ps ls Γ k x.val
      let b ← if last.isSome then (vectorParts a).map Prod.fst else some a
      let y ← go x.val (Vector.vec b n)
      let (elem, _) ← vectorParts y.val.val
      let ⟨lo, hl⟩ ← (closedSize first).toOption
      if same : y.val.val = Vector.vec elem n then
        have hy := same ▸ y.property
        match (dependent := true) last with
        | none => if ok : lo < n then pack a _ (Group.index hy hl ok) else none
        | some last => do
          let ⟨hi, hh⟩ ← (closedSize last).toOption
          if ok : lo ≤ hi ∧ hi ≤ n then pack a _ (Group.slice hy hl hh ok.1 ok.2) else none
      else none
    | e => (Elaboration.Shape.readNode w ns ps ls Γ δ (k+1) e a).map fun y => ⟨y.val, .shared y.property⟩

/-- Check nonempty vector literals even outside a family application. -/
def Operations.hookKeys {T r} (o : Operations T w r) : Elaboration.KeyExpressionHook w :=
  fun ns ps go ls Γ δ e hint =>
    (o.hook ns ps go ls Γ e hint).map fun answer => answer.bind fun u =>
      if e.val matches .vector (_ :: _) then
        if (readGroup w ns ps ls Γ δ 512 e.val u.1).isSome then .ok u
        else reject e.span "unknown or inconsistent vector element grouping"
      else .ok u

/-- Read the keys without checking the operands a second time.
The shared application checker keeps their actual lowering premises. -/
def readDomains (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (fuel : Nat) : (a : Core.Ty ps.length) → (xs : List Surface.Expr) →
    Option {v : List (Core.Ty ps.length) × Core.Ty ps.length //
      Domains (groups w ns ps ls Γ) δ a xs v.1 v.2}
  | a, [] => some ⟨([], a), .nil _⟩
  | .arr a b, x :: xs => do
    let ⟨k, hk⟩ ← readGroup w ns ps ls Γ δ fuel x.val a
    let ⟨(ds, t), ht⟩ ← readDomains w ns ps ls Γ δ fuel b xs
    return ⟨(k.val :: ds, t), .cons k hk ht⟩
  | _, _ => none

/-- Once sizes are fixed, the whole plain rank-one scheme still has to
specialize to the original grouping of *every* operand. -/
structure InstanceKeys (w : World) (ns : Namespace) (ps ls : List String) {Γ : Ctx ps.length ls.length}
    (δ : Locals Γ) (xs : List Surface.Expr) (s : Core.Scheme) (σ : Fin s.arity → Core.Ty ps.length) where
  clear : TupleShape.clear s.body
  result : Core.Ty ps.length
  domains : List (Core.Ty ps.length)
  seen : Domains (groups w ns ps ls Γ) δ (s.body.subst σ) xs domains result
  inst : Elaboration.Shape.Specialization (s := s) (TupleShape.ofClear _ clear) σ
    domains result (Elaboration.Shape.recover result)

def instanceKeys (w : World) (ns : Namespace) (ps ls : List String) {Γ : Ctx ps.length ls.length}
    (δ : Locals Γ) (xs : List Surface.Expr) (s : Core.Scheme) (σ : Fin s.arity → Core.Ty ps.length)
    (sp : Surface.Span) (fuel : Nat) : Check (InstanceKeys w ns ps ls δ xs s σ) :=
  if clear : TupleShape.clear s.body then do
    let some ⟨(ds, a), seen⟩ := readDomains w ns ps ls Γ δ fuel (s.body.subst σ) xs
      | reject sp "unknown or inconsistent numeric operand grouping"
    let some inst := Elaboration.Shape.specialize (s := s) (TupleShape.ofClear _ clear) σ ds a
        (Elaboration.Shape.recover a)
      | reject sp "undetermined or inconsistent numeric argument grouping"
    return ⟨clear, a, ds, seen, inst⟩
  else reject sp "missing grouping of the numeric signature"

end Silmaril.Logic.Lem.Numeric.Adapter
