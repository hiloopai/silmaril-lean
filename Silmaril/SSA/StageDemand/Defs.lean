module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Defs

/-! An independent obstruction for Neel Krishnaswami's lazy observer.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/stage-demand.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.StageDemand

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] {W Fml Y : Type u}

/-- In the states in `U`, the observer must collect a result before it can
mark or leave `U`. Late bindings rename the observer by swaps. -/
structure WaitsForResult (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (F : E.Q → Prop) (U : Set E.Q) : Prop where
  /-- Binding a stand-in keeps the observer in the waiting set. -/
  swap : ∀ (w a : 𝔸) q, q ∈ U → FinPerm.swap w a • q ∈ U
  /-- No rest-thread step can count as a mark while waiting. -/
  unmarked : ∀ q ∈ U, ¬ F q
  /-- Non-collection moves may take place, but cannot mark or end the wait. -/
  other : ∀ q B N l b q', q ∈ U → E.move q B N l b q' →
    (∀ t y p tk, l ≠ .cont t y p tk) → q' ∈ U ∧ b = false

end SSA.Pool.StageDemand
