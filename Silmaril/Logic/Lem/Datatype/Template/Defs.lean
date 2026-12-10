module

public import Silmaril.Logic.Lem.Core.Defs

/-! # Alias bodies with open numeric parameters -/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype

open Core

abbrev Sizes (l : Nat) := Fin l → Nat

/-- Before numeric specialization, nominal applications carry expressions. -/
inductive Template (n l : Nat) where
  | param (i : Fin n)
  | bool | nat
  | list (a : Template n l)
  | prod (a b : Template n l)
  | arr (a b : Template n l)
  | named (c : TypeCtor) (sizes : Fin c.numArity → NumExpr l)
      (args : Fin c.arity → Template n l)

namespace Template

variable {n l m k : Nat}

def type (ν : Sizes l) : Template n l → Ty n
  | .param i => .param i
  | .bool => .bool
  | .nat => .nat
  | .list a => .list (a.type ν)
  | .prod a b => .prod (a.type ν) (b.type ν)
  | .arr a b => .arr (a.type ν) (b.type ν)
  | .named c ns ts => .specialize c ns ν fun i => (ts i).type ν

/-- Simultaneous substitution, including the numeric arguments of nested applications. -/
def subst (σ : Fin n → Template m k) (τ : Fin l → NumExpr k) : Template n l → Template m k
  | .param i => σ i
  | .bool => .bool
  | .nat => .nat
  | .list a => .list (a.subst σ τ)
  | .prod a b => .prod (a.subst σ τ) (b.subst σ τ)
  | .arr a b => .arr (a.subst σ τ) (b.subst σ τ)
  | .named c ns ts => .named c (fun i => (ns i).subst τ) fun i => (ts i).subst σ τ

/-- The old model suffices for these fields, including both sides of every arrow. -/
def Uses (old : List TypeCtor) : Template n l → Prop
  | .param _ | .bool | .nat => True
  | .list a => a.Uses old
  | .prod a b | .arr a b => a.Uses old ∧ b.Uses old
  | .named c _ ts => c ∈ old ∧ ∀ i, (ts i).Uses old

instance decUses (old : List TypeCtor) (t : Template n l) : Decidable (t.Uses old) :=
  match t with
  | .param _ | .bool | .nat => isTrue trivial
  | .list a => decUses old a
  | .prod a b | .arr a b =>
    letI := decUses old a
    letI := decUses old b
    inferInstanceAs (Decidable (a.Uses old ∧ b.Uses old))
  | .named c _ ts =>
    letI (i : Fin c.arity) := decUses old (ts i)
    inferInstanceAs (Decidable (c ∈ old ∧ ∀ i, (ts i).Uses old))

def param? : Template n l → Option (Fin n)
  | .param i => some i
  | _ => none

end Template

def Agrees (old : List TypeCtor) (I J : TypeModel) : Prop :=
  ∀ c ∈ old, I.interpret c = J.interpret c

end Silmaril.Logic.Lem.Datatype
