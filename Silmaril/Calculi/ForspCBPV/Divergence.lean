module

public import Silmaril.Calculi.ForspCBPV.Lambda

/-!
# Infinite evaluation

A demand edge goes to a required subevaluation, with finite derivations for
all earlier premises. An infinite chain witnesses divergence. A lookup
failure or other stuck computation does not itself give an edge.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspCBPV

variable {D : Type}

def Infinite {α : Type} (edge : α → α → Prop) (a : α) : Prop :=
  ∃ path : Nat → α, path 0 = a ∧ ∀ i, edge (path i) (path (i + 1))

inductive Demand (δ : Ops D) : Env D × Comp D → Env D × Comp D → Prop where
  | bound {ρ m x n} : Demand δ (ρ, .bind m x n) (ρ, m)
  | bind {ρ m x n a} : Eval δ ρ m (.ret a) → Demand δ (ρ, .bind m x n) (.bind x a ρ, n)
  | force {ρ v m σ} : v.eval ρ = some (.thunk m σ) → Demand δ (ρ, .force v) (σ, m)
  | operator {ρ m v a} : v.eval ρ = some a → Demand δ (ρ, .app m v) (ρ, m)
  | app {ρ m v a x n σ} :
      v.eval ρ = some a → Eval δ ρ m (.lam x n σ) →
      Demand δ (ρ, .app m v) (.bind x a σ, n)
  | fix {ρ x m} : Demand δ (ρ, .fix x m) (ρ.unfold x m, m)
  | recur {ρ v x m σ} :
      v.eval ρ = some (.self x m σ) → Demand δ (ρ, .force v) (σ.unfold x m, m)

def Diverges (δ : Ops D) (ρ : Env D) (m : Comp D) : Prop := Infinite (Demand δ) (ρ, m)

namespace CBV

inductive Demand : Context D × Term D → Context D × Term D → Prop where
  | operator {ρ f a} : Demand (ρ, .app f a) (ρ, f)
  | operand {ρ f a x m σ} : Eval ρ f (.lam x m σ) → Demand (ρ, .app f a) (ρ, a)
  | body {ρ f a x m σ v} :
      Eval ρ f (.lam x m σ) → Eval ρ a v → Demand (ρ, .app f a) (.bind x v σ, m)

def Diverges (ρ : Context D) (m : Term D) : Prop := Infinite Demand (ρ, m)

end CBV

namespace CBN

inductive Demand : Context D × Term D → Context D × Term D → Prop where
  | var {ρ x a σ} : ρ.find x = some (a, σ) → Demand (ρ, .var x) (σ, a)
  | operator {ρ f a} : Demand (ρ, .app f a) (ρ, f)
  | body {ρ f a x m σ} : Eval ρ f (.lam x m σ) → Demand (ρ, .app f a) (.bind x a ρ σ, m)

def Diverges (ρ : Context D) (m : Term D) : Prop := Infinite Demand (ρ, m)

end CBN
end Silmaril.Calculi.ForspCBPV
