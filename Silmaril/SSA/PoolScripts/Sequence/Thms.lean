module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Sequence

/-! Enumerating moves of Neel Krishnaswami's marked systems. -/

public section
namespace SSA.PoolScripts

/-- Enumerate every move of one infinite run, including the unmarked
ones. Each is preceded by a finite, possibly empty stretch of steps. -/
theorem infinite_sequence {V : Type*} {T : Sys V} {x : V} (h : T.Inf x) :
    ∃ (a : ℕ → V) (b : ℕ → Bool), a 0 = x ∧
      (∀ i, ∃ z, T.SReach (a i) z ∧ T.move z (b i) (a (i+1))) ∧
      ∀ i, ∃ j, i ≤ j ∧ b j = true :=
  Proofs.infinite_sequence h

end SSA.PoolScripts
