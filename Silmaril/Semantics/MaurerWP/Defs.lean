module

/-! Deterministic partial steps over a fixed instruction alphabet and state space.
The observation is the final state. Undefined behavior has no guaranteed outcome. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerWP

universe u v
variable {α : Type u} {σ : Type v}

/-- `none` marks an undefined instruction at this particular input state. -/
abbrev Model (α : Type u) (σ : Type v) := α → σ → Option σ

/-- `n` refines `m` by preserving every defined transition of `m`. -/
def Submodel (m n : Model α σ) : Prop :=
  ∀ a s t, m a s = some t → n a s = some t

/-- Run from left to right. The first undefined step aborts the word. -/
def run (m : Model α σ) : List α → σ → Option σ
  | [], s => some s
  | a :: w, s => (m a s).bind (run m w)

/-- Strict weakest precondition. A successful final state must exist. -/
def wp (m : Model α σ) (w : List α) (Q : σ → Prop) (s : σ) : Prop :=
  ∃ t, run m w s = some t ∧ Q t

/-- Embed a total step function without changing its alphabet or states. -/
def total (f : α → σ → σ) : Model α σ := fun a s => some (f a s)

end Silmaril.Semantics.MaurerWP
