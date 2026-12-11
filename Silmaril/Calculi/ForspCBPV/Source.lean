module

/-!
# Weak evaluation for a fragment of call-by-push-value

Values and computations have different syntax. A terminal computation is a
return or a lambda. A recursive variable denotes a suspended unfolding.
These rules do not mention Forsp, an operand stack or an evaluation budget.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspCBPV

/-- The two administrative binders cannot capture a source lambda variable. -/
inductive Ident where
  | user (name : String)
  | fn
  | arg
  deriving DecidableEq, Repr

mutual
  inductive Value (D : Type) where
    | var (x : Ident)
    | lit (d : D)
    | thunk (body : Comp D)

  inductive Comp (D : Type) where
    | ret (v : Value D)
    | bind (m : Comp D) (x : Ident) (n : Comp D)
    | force (v : Value D)
    | lam (x : Ident) (body : Comp D)
    | app (m : Comp D) (v : Value D)
    | fix (self : Ident) (body : Comp D)
    | prim (op : String) (left right : Value D)
end

mutual
  inductive Val (D : Type) where
    | lit (d : D)
    | thunk (body : Comp D) (env : Env D)
    | self (x : Ident) (body : Comp D) (env : Env D)

  inductive Env (D : Type) where
    | nil
    | bind (x : Ident) (v : Val D) (tail : Env D)
end

inductive Terminal (D : Type) where
  | ret (v : Val D)
  | lam (x : Ident) (body : Comp D) (env : Env D)

/-- Ground binary operations are partial. An absent operation has no evaluation rule. -/
abbrev Ops (D : Type) := String → D → D → Option D

variable {D : Type}

def Env.find (x : Ident) : Env D → Option (Val D)
  | .nil => none
  | .bind y v tail => if x = y then some v else tail.find x

def Value.eval (env : Env D) : Value D → Option (Val D)
  | .var x => env.find x
  | .lit d => some (.lit d)
  | .thunk m => some (.thunk m env)

/-- Reconstruct the recursive binding in its defining environment on each use. -/
def Env.unfold (env : Env D) (x : Ident) (body : Comp D) : Env D :=
  .bind x (.self x body env) env

/-- A finite derivation may use the recursive binding arbitrarily many times. -/
inductive Eval (δ : Ops D) : Env D → Comp D → Terminal D → Prop where
  | ret {ρ v a} : v.eval ρ = some a → Eval δ ρ (.ret v) (.ret a)
  | bind {ρ m x n a t} :
      Eval δ ρ m (.ret a) → Eval δ (.bind x a ρ) n t → Eval δ ρ (.bind m x n) t
  | force {ρ v m σ t} :
      v.eval ρ = some (.thunk m σ) → Eval δ σ m t → Eval δ ρ (.force v) t
  | lam {ρ x m} : Eval δ ρ (.lam x m) (.lam x m ρ)
  | app {ρ m v a x n σ t} :
      v.eval ρ = some a → Eval δ ρ m (.lam x n σ) → Eval δ (.bind x a σ) n t →
      Eval δ ρ (.app m v) t
  | fix {ρ x m t} :
      Eval δ (ρ.unfold x m) m t → Eval δ ρ (.fix x m) t
  | recur {ρ v x m σ t} :
      v.eval ρ = some (.self x m σ) → Eval δ (σ.unfold x m) m t →
      Eval δ ρ (.force v) t
  | prim {ρ op l r a b c} :
      l.eval ρ = some (.lit a) → r.eval ρ = some (.lit b) → δ op a b = some c →
      Eval δ ρ (.prim op l r) (.ret (.lit c))

end Silmaril.Calculi.ForspCBPV
