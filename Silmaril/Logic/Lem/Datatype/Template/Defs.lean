module

public import Silmaril.Logic.Lem.Numeric.Defs

/-! # Alias bodies with open numeric parameters -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype

open Core

abbrev Sizes := Numeric.Assignment
abbrev Template := Numeric.Ty

/-- An ordinary entry has no length slots and hence only one instance. -/
def Adapter.anchor {k : Nat} : Sizes k := fun _ => 0

namespace Template

variable {n l : Nat}

/-- A unary type application uses a constant function. Substitution can
then reduce under its binder without inspecting an unknown `Fin 1` index. -/
def arguments : (xs : List (Template n l)) → Fin xs.length → Template n l
  | [x] => fun _ => x
  | xs => xs.get

theorem arguments_eq (xs : List (Template n l)) : arguments xs = xs.get := by
  match xs with
  | [x] => funext i; simp [arguments]
  | [] | _ :: _ :: _ => rfl

/-- The empty substitution erases to the constructor's size vector even
under a binder. Nonempty substitutions retain their source order. -/
def lengthArgs : (xs : List (NumExpr l)) → Fin xs.length → NumExpr l
  | [] => fun _ => .lit 0
  | xs => xs.get

theorem lengthArgs_eq (xs : List (NumExpr l)) : lengthArgs xs = xs.get := by
  cases xs with
  | nil => funext i; exact i.elim0
  | cons _ _ => rfl

theorem eval_noLengths (ν : Sizes l) :
    (fun i => (lengthArgs [] i).eval ν) = Adapter.anchor := rfl

/-- The old model suffices for these fields, including both sides of every arrow. -/
def Uses (old : List TypeCtor) : Template n l → Prop
  | .param _ | .bool | .nat => True
  | .list a => Uses old a
  | .prod a b | .arr a b => Uses old a ∧ Uses old b
  | .named c _ ts => c ∈ old ∧ ∀ i, Uses old (ts i)

instance decUses (old : List TypeCtor) (t : Template n l) : Decidable (t.Uses old) :=
  match t with
  | .param _ | .bool | .nat => isTrue trivial
  | .list a => decUses old a
  | .prod a b | .arr a b =>
    letI := decUses old a
    letI := decUses old b
    inferInstanceAs (Decidable (Uses old a ∧ Uses old b))
  | .named c _ ts =>
    letI (i : Fin c.arity) := decUses old (ts i)
    inferInstanceAs (Decidable (c ∈ old ∧ ∀ i, Uses old (ts i)))

def param? : Template n l → Option (Fin n)
  | .param i => some i
  | _ => none

end Template

def Agrees (old : List TypeCtor) (I J : TypeModel) : Prop :=
  ∀ c ∈ old, I.interpret c = J.interpret c

end Silmaril.Logic.Lem.Datatype
