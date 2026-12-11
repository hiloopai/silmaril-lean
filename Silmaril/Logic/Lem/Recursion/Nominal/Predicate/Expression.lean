module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Defs
public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Source

/-! # Scoped Boolean expressions in a constructor clause -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate
open Elaboration Surface
open Collect (Locals)
open Traversal (localName)
open Ranked.Accumulator (grouped)

variable {n : Nat} (env : Locals n)

def Free (path : Path) (k : Elaboration.Key) : Prop :=
  path.root.val ∉ env.names ∧ env.ns.Resolves (components path) k

def free? (path : Path) : Option {k // Free env path k} := do
  let k ← (env.ns.resolve path.root.span (components path)).toOption
  if h : path.root.val ∉ env.names then return ⟨k.val, h, k.property⟩ else none

variable {a : Subject} {s : Datatype.Field a.header}

/-- Bind the child exactly at the position permitted by the declared type.
The traversal checker excludes shadowing and any call on the enclosing value. -/
def Reads (x : String) (e : ExprNode) : {s : Datatype.Field a.header} → Read a s → Prop
  | _, .child => Collect.Uses env x .child e
  | _, .each => Traversal.Visits env.ns false env.fn x [] (env.names.erase env.fn |>.erase x) e
  | _, .paired _ => Traversal.Visits env.ns true env.fn x [] (env.names.erase env.fn |>.erase x) e

def reads? (x : String) (e : ExprNode) : {s : Datatype.Field a.header} → (r : Read a s) →
    Option (PLift (Reads env x e r))
  | _, .child => Collect.uses? env x .child e
  | _, .each => Traversal.visit? env.ns false env.fn x [] (env.names.erase env.fn |>.erase x) e
  | _, .paired _ => Traversal.visit? env.ns true env.fn x [] (env.names.erase env.fn |>.erase x) e

def read? (a : Subject) : (s : Datatype.Field a.header) → Option (Read a s)
  | .member i => if h : a.root = i then some (h ▸ .child) else none
  | .list (.member i) => if h : a.root = i then some (h ▸ .each) else none
  | .list (.prod (.atom k) (.member i)) => if h : a.root = i then some (h ▸ .paired k) else none
  | _ => none

variable {p : Option Prior} {c : a.tag} (ls : Locals (a.group.layout a.root c).arity)

inductive Lowers : ExprNode → Clause a p c → Prop where
  | lit (b) : Lowers (.lit (.bool b)) (.lit b)
  | slot {j r e} : Reads ls (ls.binders j) e r → Lowers e (.slot j r)
  | apply {j k path i e h eq} : Free ls path k → p.map Prior.key = some k →
      localName e = some (ls.binders j) → Lowers (.app ⟨i, .ident path⟩ e) (.apply j h eq)
  | both {op x y u v} : Free ls ⟨op, []⟩ ["Bool","&&"] →
      Lowers (grouped x.val) u → Lowers (grouped y.val) v → Lowers (.binop x op y) (.both u v)

/-- Untrusted proposal. All calls are rechecked against one typed prior. -/
def prior? : Nat → ExprNode → Option Prior
  | 0, _ => none
  | n+1, .binop x _ y => prior? n (grouped x.val) <|> prior? n (grouped y.val)
  | _+1, .app ⟨_, .ident path⟩ x => do
    let k ← free? ls path
    let y ← localName x
    let j ← (List.finRange _).find? fun j => ls.binders j == y
    let arg := (a.field c j).type Fin.elim0
    -- Normalize the empty parameter vector of a recursive member to
    -- the one in an earlier ground annotation. Lowering rechecks equality.
    let arg := match arg with
      | .named head lens args => .named head lens (Core.nominalArgs .bool args)
      | _ => arg
    return ⟨k.val, arg⟩
  | _, _ => none

def lowerPrior? : (e : ExprNode) → Option {u : Clause a p c // Lowers ls e u}
  | .app ⟨_, .ident path⟩ e => do
    let k ← free? ls path
    (List.finRange _).findSome? fun j : a.slot c =>
      if h : p.isSome ∧ (a.field c j).type Fin.elim0 = domain p ∧
          p.map Prior.key = some k.val ∧ localName e = some (ls.binders j) then
        some ⟨.apply j h.1 h.2.1, .apply k.property h.2.2.1 h.2.2.2⟩
      else none
  | _ => none

def lower? : Nat → (e : ExprNode) → Option {u : Clause a p c // Lowers ls e u}
  | 0, _ => none
  | _+1, .lit (.bool b) => some ⟨.lit b, .lit b⟩
  | fuel+1, .binop x op y => do
    let k ← free? ls ⟨op, []⟩
    if h : k.val = ["Bool","&&"] then
      let l ← lower? fuel (grouped x.val)
      let r ← lower? fuel (grouped y.val)
      return ⟨.both l.val r.val, .both (h ▸ k.property) l.property r.property⟩
    else none
  | _+1, e => lowerPrior? ls e <|> (List.finRange _).findSome? fun j => do
    let r ← read? a (a.field c j)
    let ⟨ok⟩ ← reads? ls (ls.binders j) e r
    return ⟨.slot j r, .slot ok⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate
