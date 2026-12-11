module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Execution.Defs

/-! Finite big-step semantics for partial primitives. These rules use operand outcomes
and recursive calls to subregions. Back edges are inductive. No region evaluator or
iteration operator occurs in the rules. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

universe v w
variable {V L α : Type w} {F : Type v}

/-- One or more handler invocations, ending at a label other than the loop label. -/
inductive Repeat (ℓ : L) (call : α × (V → α) → Transfer V L α → Prop) :
    α × (V → α) → Transfer V L α → Prop
  | done {p e} : call p e → e.1 ≠ ℓ → Repeat ℓ call p e
  | again {p q e} : call p (ℓ, q) → Repeat ℓ call q e → Repeat ℓ call p e

variable [DecidableEq V] [DecidableEq L]

/-- A finite run keeps the store at each jump, including the final transfer. -/
def Runs (m : Model F Part α) : Loop.Region V L F → (V → α) → Transfer V L α → Prop
  | .br ℓ a, σ, e => e = (ℓ, a.eval m σ, σ)
  | .let1 x o r, σ, e => ∃ a ∈ o.eval m σ, Runs m r (upd σ x a) e
  | .let2 x y o r, σ, e => ∃ a ∈ o.eval m σ, ∃ p ∈ m.unpair a, Runs m r (upd (upd σ x p.1) y p.2) e
  | .case o x r y s, σ, e => ∃ a ∈ o.eval m σ, ∃ c ∈ m.split a, match c with
      | .inl u => Runs m r (upd σ x u) e
      | .inr v => Runs m s (upd σ y v) e
  | .join r ℓ x t, σ, e => ∃ j, Runs m r σ j ∧
      if j.1 = ℓ then Runs m t (upd j.2.2 x j.2.1) e else e = j
  | .loop r ℓ x t, σ, e => ∃ j, Runs m r σ j ∧
      if j.1 = ℓ then Repeat ℓ (fun p => Runs m t (upd p.2 x p.1)) j.2 e else e = j

/-- Observable finite runs hide the last register file. -/
def Returns (m : Model F Part α) (r : Loop.Region V L F) (σ : V → α) (b : L × α) : Prop :=
  ∃ e, Runs m r σ e ∧ obs e = b

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured
