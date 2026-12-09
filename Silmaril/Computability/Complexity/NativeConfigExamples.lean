module

public import Silmaril.Computability.Complexity.NativeConfig

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability.UniformHaltingClock

example {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (state : σ) (stackData : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (.halt : Turing.TM2.Stmt Γ Λ σ) state stackData =
      ⟨none, state, stackData⟩ :=
  stepAux_halt state stackData

example {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (f : σ → Option (Γ k) → σ) (q : Turing.TM2.Stmt Γ Λ σ)
    (state : σ) (stackData : ∀ k, List (Γ k)) (empty : stackData k = []) :
    Turing.TM2.stepAux (.pop k f q) state stackData =
      Turing.TM2.stepAux q (f state none) (Function.update stackData k []) :=
  stepAux_pop_empty k f q state stackData empty

end Silmaril.Computability.Complexity
