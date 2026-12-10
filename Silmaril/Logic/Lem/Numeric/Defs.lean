module

public import Silmaril.Logic.Lem.Core.Defs

/-! # Lem monotypes and rank-one schemes before numeric specialization -/

@[expose] public section

namespace Silmaril.Logic.Lem.Numeric

open Core (NumExpr TypeCtor TypeModel TyEnv)

abbrev Assignment (k : Nat) := Fin k → Nat

/-- Both operands are natural polynomials. Source `u >= v` becomes `le v u`. -/
inductive Constraint (k : Nat) where
  | eq (a b : NumExpr k)
  | le (a b : NumExpr k)
  deriving DecidableEq, Repr

variable {n m k l : Nat}

def Constraint.holds (ν : Assignment k) : Constraint k → Prop
  | .eq a b => a.eval ν = b.eval ν
  | .le a b => a.eval ν ≤ b.eval ν

instance (ν : Assignment k) (c : Constraint k) : Decidable (c.holds ν) :=
  match c with
  | .eq a b => inferInstanceAs (Decidable (a.eval ν = b.eval ν))
  | .le a b => inferInstanceAs (Decidable (a.eval ν ≤ b.eval ν))

def Constraint.subst (σ : Fin k → NumExpr l) : Constraint k → Constraint l
  | .eq a b => .eq (a.subst σ) (b.subst σ)
  | .le a b => .le (a.subst σ) (b.subst σ)

abbrev Satisfies (cs : List (Constraint k)) (ν : Assignment k) := ∀ c ∈ cs, c.holds ν

abbrev Entails (cs : List (Constraint k)) (c : Constraint k) :=
  ∀ ν, Satisfies cs ν → c.holds ν

/-- The two finite parameter spaces are disjoint, including inside nominal arguments. -/
inductive Ty (n k : Nat) where
  | param (i : Fin n)
  | bool
  | nat
  | list (a : Ty n k)
  | prod (a b : Ty n k)
  | arr (a b : Ty n k)
  | named (c : TypeCtor) (sizes : Fin c.numArity → NumExpr k) (args : Fin c.arity → Ty n k)

/-- Lift an ordinary Core scheme body at symbolic type arguments. -/
def Ty.ofCore (τ : Fin m → Ty n k) : Core.Ty m → Ty n k
  | .param i => τ i
  | .bool => .bool
  | .nat => .nat
  | .list a => .list (ofCore τ a)
  | .prod a b => .prod (ofCore τ a) (ofCore τ b)
  | .arr a b => .arr (ofCore τ a) (ofCore τ b)
  | .named c ws as => .named c (fun i => .lit (ws i)) (fun i => ofCore τ (as i))

def Ty.subst (τ : Fin n → Ty m l) (σ : Fin k → NumExpr l) : Ty n k → Ty m l
  | .param i => τ i
  | .bool => .bool
  | .nat => .nat
  | .list a => .list (a.subst τ σ)
  | .prod a b => .prod (a.subst τ σ) (b.subst τ σ)
  | .arr a b => .arr (a.subst τ σ) (b.subst τ σ)
  | .named c ws as => .named c (fun i => (ws i).subst σ) (fun i => (as i).subst τ σ)

/-- Erase numeric syntax only. Core retains every nominal head and evaluated size. -/
def Ty.erase (ν : Assignment k) : Ty n k → Core.Ty n
  | .param i => .param i
  | .bool => .bool
  | .nat => .nat
  | .list a => .list (a.erase ν)
  | .prod a b => .prod (a.erase ν) (b.erase ν)
  | .arr a b => .arr (a.erase ν) (b.erase ν)
  | .named c ws as => .specialize c ws ν (fun i => (as i).erase ν)

/-- Direct interpretation under both parameter environments. -/
def Ty.denote [TypeModel] (ν : Assignment k) (δ : TyEnv n) : Ty n k → HOL.Pointed
  | .param i => δ i
  | .bool => ⟨Bool, false⟩
  | .nat => ⟨Nat, 0⟩
  | .list a => Core.listCarrier (a.denote ν δ)
  | .prod a b => Core.prodCarrier (a.denote ν δ) (b.denote ν δ)
  | .arr a b => Core.arrCarrier (a.denote ν δ) (b.denote ν δ)
  | .named c ws as => TypeModel.interpret c (fun i => (ws i).eval ν) (fun i => (as i).denote ν δ)

structure Scheme (n k : Nat) where
  ranges : List (Constraint k)
  body : Ty n k

def Scheme.subst (s : Scheme n k) (σ : Fin k → NumExpr l) : Scheme n l :=
  ⟨s.ranges.map (·.subst σ), s.body.subst .param σ⟩

def Scheme.specialize? (s : Scheme n k) (ν : Assignment k) : Option Core.Scheme :=
  if Satisfies s.ranges ν then some ⟨n, s.body.erase ν⟩ else none

end Silmaril.Logic.Lem.Numeric
