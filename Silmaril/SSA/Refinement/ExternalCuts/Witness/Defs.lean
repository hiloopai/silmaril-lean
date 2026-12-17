module

public import Silmaril.SSA.Refinement.ExternalCuts.Example.Defs
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms

/-! The permitted stationary test from Neel Krishnaswami's (N1). -/

@[expose] public section

namespace SSA.ExternalCuts.HalfLock

open Designated.Ref Designated.SC.Std Pool
open scoped ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The level-zero lock formula used in the half share. -/
def invariant (γ : (model 𝔸).env context) : (thr 𝔸).Fml := lockR.wk.at γ

/-- The exact input of the typed fork. -/
def input (γ : (model 𝔸).env context) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml :=
  (cell (Heap 𝔸) (lockName γ) (halfCell false (invariant γ)), Obs.obs ((1 : ℕ) : WithTop ℕ) ∅)

/-- The other half is held outside the unit. -/
def holder (γ : (model 𝔸).env context) : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml :=
  cell (Heap 𝔸) (lockName γ) (halfCell true (invariant γ))

end

end SSA.ExternalCuts.HalfLock
