module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite.Paths

/-! # Recording finite events of successful instruction transitions -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite

open Silmaril.Isotope

universe u v w z
variable {Φ : Type u} {α : Type v} {σ : Type w} {ε : Type z}

/-- A primitive may emit any finite list, including the empty list.
The cumulative history never controls the underlying transition. -/
def record (instr : Φ → Value α → σ → Value α → σ → Prop)
    (emit : Φ → Value α → σ → Value α → σ → List ε)
    (f : Φ) (a : Value α) (s : σ × List ε) (v : Value α) (t : σ × List ε) : Prop :=
  instr f a s.1 v t.1 ∧ t.2 = s.2 ++ emit f a s.1 v t.1

/-- Forget just the history, keeping the payload and ordinary machine state. -/
def Point.forget : Point α (σ × List ε) → Point α σ
  | .entry => .entry
  | .block i a t => .block i a t.1

/-- The entry begins with an empty history. -/
def Point.history : Point α (σ × List ε) → List ε
  | .entry => []
  | .block _ _ t => t.2

end Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
