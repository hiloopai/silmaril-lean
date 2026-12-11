module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Defs
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Source

/-! # Reading ordered contributions in one constructor arm -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect
open Elaboration Surface
open Ranked.Accumulator (grouped)
open Traversal (localName childBinders)

structure Locals (n : Nat) where
  ns : Namespace
  fn : String
  parent : String
  binders : Fin n → String

variable {n : Nat} (ls : Locals n)

def Locals.names := ls.fn :: ls.parent :: List.ofFn ls.binders

/-- A free library reference in this arm, with any visible spelling. -/
def Locals.Refers (p : Path) (key : String) : Prop :=
  p.root.val ∉ ls.names ∧ ls.ns.Resolves (components p) ["List", key]

def Locals.ref? (p : Path) (key : String) : Option (PLift (ls.Refers p key)) := do
  let k ← (ls.ns.resolve p.root.span (components p)).toOption
  if h : p.root.val ∉ ls.names ∧ k.val = ["List", key] then
    return ⟨h.1, h.2 ▸ k.property⟩
  else none

/-- The inner map may project the second component of each pair. -/
inductive From (x : String) : Bool → ExprNode → Prop where
  | plain {y} : y.val = x → From x false (.ident ⟨y, []⟩)
  | paired {p i j funArg pat body input snd fst} :
    ls.Refers p "map" → localName input = some x →
    grouped funArg.val = .lambda [pat] body →
    childBinders ls.ns true pat = some (snd, [fst]) →
    snd ≠ fst → localName body = some snd →
    From x true (.app ⟨i, .app ⟨j, .ident p⟩ funArg⟩ input)

def from? (x : String) : (paired : Bool) → (u : ExprNode) → Option (PLift (From ls x paired u))
  | false, .ident ⟨y, []⟩ => if h : y.val = x then some ⟨.plain h⟩ else none
  | true, .app ⟨_, .app ⟨_, .ident p⟩ pred⟩ input => do
    let ⟨resolved⟩ ← ls.ref? p "map"
    match lam : grouped pred.val with
    | .lambda [pat] body =>
      match names : childBinders ls.ns true pat with
      | some (snd, [fst]) =>
        if h : localName input = some x ∧ snd ≠ fst ∧ localName body = some snd then
          return ⟨.paired resolved h.1 lam names h.2.1 h.2.2⟩
        else none
      | _ => none
    | _ => none
  | _, _ => none

inductive Mode where
  | item | child | many (paired : Bool)
  deriving DecidableEq

variable {v : Variant} {b : Core.Ty 0} {c : v.tag}

def Read.mode {s} : Read v b s → Mode
  | .item .. => .item
  | .child => .child
  | .each => .many false
  | .paired _ => .many true

/-- The function passed to map is the recursive function itself, possibly
eta-expanded at a single fresh variable. -/
inductive Callback (e : Expr) : Prop where
  | direct : localName e = some ls.fn → Callback e
  | eta {pat body y f arg} :
    grouped e.val = .lambda [pat] body → Traversal.binder ls.ns pat = some y →
    y ∉ ls.names → grouped body.val = .app f arg →
    localName f = some ls.fn → localName arg = some y → Callback e

def callback? (e : Expr) : Option (PLift (Callback ls e)) :=
  if h : localName e = some ls.fn then some ⟨.direct h⟩ else
  match lam : grouped e.val with
  | .lambda [pat] body => do
    let y ← (Traversal.binder ls.ns pat).attach
    match call : grouped body.val with
    | .app f arg =>
      if h : y.val ∉ ls.names ∧ localName f = some ls.fn ∧ localName arg = some y.val then
        return ⟨.eta lam y.property h.1 call h.2.1 h.2.2⟩
      else none
    | _ => none
  | _ => none

inductive Uses (x : String) : Mode → ExprNode → Prop where
  | item {e} : localName e = some x → Uses x .item (.list [e])
  | child {f e} : localName f = some ls.fn → localName e = some x → Uses x .child (.app f e)
  | many {paired i p e j k q f a} :
    ls.Refers p "concat" → grouped e.val = .app ⟨j, .app ⟨k, .ident q⟩ f⟩ a →
    ls.Refers q "map" → Callback ls f → From ls x paired (grouped a.val) →
    Uses x (.many paired) (.app ⟨i, .ident p⟩ e)

def uses? (x : String) : (m : Mode) → (e : ExprNode) → Option (PLift (Uses ls x m e))
  | .item, .list [e] => if h : localName e = some x then some ⟨.item h⟩ else none
  | .child, .app f e =>
    if h : localName f = some ls.fn ∧ localName e = some x then some ⟨.child h.1 h.2⟩ else none
  | .many paired, .app ⟨_, .ident p⟩ e => do
    let ⟨outer⟩ ← ls.ref? p "concat"
    match mapped : grouped e.val with
    | .app ⟨_, .app ⟨_, .ident q⟩ f⟩ a =>
      let ⟨inner⟩ ← ls.ref? q "map"
      let ⟨arg⟩ ← from? ls x paired (grouped a.val)
      let ⟨cb⟩ ← callback? ls f
      return ⟨.many outer mapped inner cb arg⟩
    | _ => none
  | _, _ => none

def read? (b : Core.Ty 0) : (s : Datatype.Field v.header) → Option (Read v b s)
  | .atom a => if h : a.val.erase Fin.elim0 = b then some (.item a h) else none
  | .member i => some ((Fin.eq_zero i).symm ▸ .child)
  | .list (.member i) => some ((Fin.eq_zero i).symm ▸ .each)
  | .list (.prod (.atom a) (.member i)) => some ((Fin.eq_zero i).symm ▸ .paired a)
  | _ => none

variable (env : Locals (v.slots c).arity)

/-- This grammar contains only calls at the checked field positions. -/
inductive Lowers : ExprNode → Clause v b c → Prop where
  | nil : Lowers (.list []) .nil
  | slot {j r e} : Uses env (env.binders j) r.mode e → Lowers e (.slot j r)
  | append {op x y a b} : env.Refers ⟨op, []⟩ "++" →
    Lowers (grouped x.val) a → Lowers (grouped y.val) b → Lowers (.binop x op y) (.append a b)

def lower? : Nat → (e : ExprNode) → Option {r : Clause v b c // Lowers env e r}
  | 0, _ => none
  | _+1, .list [] => some ⟨.nil, .nil⟩
  | fuel+1, .binop x op y => do
    let ⟨ref⟩ ← env.ref? ⟨op, []⟩ "++"
    let a ← lower? fuel (grouped x.val)
    let d ← lower? fuel (grouped y.val)
    return ⟨.append a.val d.val, .append ref a.property d.property⟩
  | _+1, e => (List.finRange _).findSome? fun j => do
    let r ← read? b ((v.slots c).field j)
    let ⟨ok⟩ ← uses? env (env.binders j) r.mode e
    return ⟨.slot j r, .slot ok⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Collect
