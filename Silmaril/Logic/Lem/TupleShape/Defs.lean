module

public import Silmaril.Logic.Lem.Numeric.Defs

/-! # Source tuple boundaries in type keys

The keys use the ordinary type languages, so nominal profiles,
substitution and first-order matching need no additional syntax.
Only the lowered type may be used as a Core carrier.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.TupleShape
open Core (TypeCtor Ty)
variable {n k : Nat}

def tupleHead (width : Nat) : TypeCtor := ⟨[], "#tuple", width, 0⟩

/-- Only the exact private head, with at least three slots, denotes a
flat tuple. A qualified or sized lookalike never denotes a tuple. -/
def tagged (c : TypeCtor) : Bool := decide (c = tupleHead c.arity ∧ 3 ≤ c.arity)

def tuple (ts : List (Ty n)) : Ty n :=
  match ts with
  | [a, b] => .prod a b
  | ts => .named (tupleHead ts.length) Fin.elim0 ts.get

/-- Exclude the reserved name at *every* nominal node, even for
imported or generated Core constructors. Only keys may use a tag. -/
def allowed (keys : Bool) : Ty n → Bool
  | .prod a b | .arr a b => allowed keys a && allowed keys b
  | .list a => allowed keys a
  | .named c _ ts => (c.name != "#tuple" || keys && tagged c) && (List.ofFn fun i => allowed keys (ts i)).all id
  | _ => true

abbrev Ordinary (a : Ty n) : Prop := allowed false a = true
abbrev Valid (a : Ty n) : Prop := allowed true a = true

/-- Can a key be recovered uniquely from this carrier alone? -/
def clear : Ty n → Bool
  | .prod _ (.prod ..) => false
  | .prod a b | .arr a b => clear a && clear b
  | .list a => clear a
  | .named c _ ts => c.name != "#tuple" && (List.ofFn fun i => clear (ts i)).all id
  | _ => true

/-- Right-associated product of a nonempty sequence. -/
def nest {α : Type} (pair : α → α → α) (x : α) : List α → α
  | [] => x
  | y :: ys => pair x (nest pair y ys)

/-- Shared nominal case of Core and symbolic lowering. -/
def rebuild {α : Type} (pair : α → α → α) (c : TypeCtor) (named : (Fin c.arity → α) → α)
    (args : Fin c.arity → α) : α :=
  if tagged c then
    match List.ofFn args with
    | a :: b :: d :: ts => pair a (pair b (nest pair d ts))
    | _ => named args
  else named args

def lower : Ty n → Ty n
  | .prod a b => .prod (lower a) (lower b)
  | .arr a b => .arr (lower a) (lower b)
  | .list a => .list (lower a)
  | .named c ws ts => rebuild .prod c (.named c ws) fun i => lower (ts i)
  | a => a

/-- A key for a given carrier. The equality checks representation.
A source judgment must separately justify which key was written. -/
abbrev Key (a : Ty n) := {x : Ty n // Valid x ∧ lower x = a}

namespace Symbolic

def tuple (ts : List (Numeric.Ty n k)) : Numeric.Ty n k :=
  match ts with
  | [a, b] => .prod a b
  | ts => .named (tupleHead ts.length) Fin.elim0 ts.get

def allowed (keys : Bool) : Numeric.Ty n k → Bool
  | .prod a b | .arr a b => allowed keys a && allowed keys b
  | .list a => allowed keys a
  | .named c _ ts => (c.name != "#tuple" || keys && tagged c) && (List.ofFn fun i => allowed keys (ts i)).all id
  | _ => true

abbrev Ordinary (a : Numeric.Ty n k) : Prop := allowed false a = true
abbrev Valid (a : Numeric.Ty n k) : Prop := allowed true a = true

def lower : Numeric.Ty n k → Numeric.Ty n k
  | .prod a b => .prod (lower a) (lower b)
  | .arr a b => .arr (lower a) (lower b)
  | .list a => .list (lower a)
  | .named c ws ts => rebuild .prod c (.named c ws) fun i => lower (ts i)
  | a => a

abbrev Key (a : Numeric.Ty n k) := {x : Numeric.Ty n k // Valid x ∧ lower x = a}

end Symbolic
end Silmaril.Logic.Lem.TupleShape
