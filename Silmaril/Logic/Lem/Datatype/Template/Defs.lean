module

public import Silmaril.Logic.Lem.Numeric.Defs
public import Silmaril.Logic.Lem.Core.Arguments

/-! # Alias bodies with open numeric parameters -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype

open Core

abbrev Sizes := Numeric.Assignment
abbrev Template := Numeric.Ty

/-- Use the same empty vector as length-free Core signatures.
Parameterized entries keep their all-zero anchor. -/
def Adapter.anchor : {k : Nat} → Sizes k
  | 0 => Fin.elim0
  | _+1 => fun _ => 0

theorem Adapter.anchor_eq (k : Nat) : (anchor : Sizes k) = fun _ => 0 := by
  cases k with
  | zero => funext i; exact i.elim0
  | succ _ => rfl

namespace Template

variable {n l : Nat}

/-- Expose each type argument in declaration order. The empty vector
erases to the same function in every parameter context. -/
def arguments (xs : List (Template n l)) : Fin xs.length → Template n l :=
  Core.nominalArgs .bool xs.get

theorem arguments_eq (xs : List (Template n l)) : arguments xs = xs.get := Core.nominalArgs_eq _ _

/-- Keep the constructor's empty size vector. A singleton is constant
under a binder, so an annotated width reduces like a specialized one. -/
def lengthArgs : (xs : List (NumExpr l)) → Fin xs.length → NumExpr l
  | [] => fun i => .lit i.elim0
  | xs => Core.unaryArgs xs.get

theorem lengthArgs_eq (xs : List (NumExpr l)) : lengthArgs xs = xs.get := by
  cases xs with
  | nil => funext i; exact i.elim0
  | cons _ _ => exact Core.unaryArgs_eq _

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
