module

public import Silmaril.Logic.HOL.Semantics

/-! # Resolved type operators and numeric arguments of Lem -/

@[expose] public section

namespace Silmaril.Logic.Lem.Core

/-- Identity and saturated profile of a resolved operator. The linker partitions
the source parameters into type and numeric slots, preserving order within each. -/
structure TypeCtor where
  modulePath : List String
  name : String
  arity : Nat
  numArity : Nat
  deriving DecidableEq, Repr

/-- Lem's length expressions after numeric names have been resolved. -/
inductive NumExpr (k : Nat) where
  | var (i : Fin k)
  | lit (v : Nat)
  | add (x y : NumExpr k)
  | mul (x y : NumExpr k)
  deriving DecidableEq, Repr

variable {k l : Nat}

def NumExpr.eval (ν : Fin k → Nat) : NumExpr k → Nat
  | .var i => ν i
  | .lit v => v
  | .add x y => x.eval ν + y.eval ν
  | .mul x y => x.eval ν * y.eval ν

def NumExpr.subst (σ : Fin k → NumExpr l) : NumExpr k → NumExpr l
  | .var i => σ i
  | .lit v => .lit v
  | .add x y => .add (x.subst σ) (y.subst σ)
  | .mul x y => .mul (x.subst σ) (y.subst σ)

theorem NumExpr.eval_subst (e : NumExpr k) (σ : Fin k → NumExpr l) (ν : Fin l → Nat) :
    (e.subst σ).eval ν = e.eval (fun i => (σ i).eval ν) := by
  induction e <;> simp only [eval, subst, *]

abbrev TypeCtor.Meaning (c : TypeCtor) :=
  (Fin c.numArity → Nat) → (Fin c.arity → HOL.Pointed) → HOL.Pointed

/-- A fixed interpretation of type operators, shared by the term models
and their reducts. The point witnesses nonemptiness at every instance. -/
class TypeModel where
  interpret : (c : TypeCtor) → c.Meaning

/-- A starting interpretation for a client using only built-in types.
This is deliberately not a global instance. -/
@[instance_reducible] def TypeModel.unit : TypeModel :=
  ⟨fun _ _ _ => ⟨Unit, ()⟩⟩

/-- Replace exactly one operator's interpretation. -/
@[instance_reducible] def TypeModel.bind (M : TypeModel) (c : TypeCtor)
    (f : c.Meaning) : TypeModel where
  interpret d := if h : c = d then h ▸ f else M.interpret d

@[simp] theorem TypeModel.bind_self (M : TypeModel) (c : TypeCtor) (f : c.Meaning) :
    (M.bind c f).interpret c = f := dite_eq_left rfl

theorem TypeModel.bind_other (M : TypeModel) {c d : TypeCtor} (h : c ≠ d) (f : c.Meaning) :
    (M.bind c f).interpret d = M.interpret d := dite_eq_right h

end Silmaril.Logic.Lem.Core
