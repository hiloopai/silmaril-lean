module

public import Silmaril.SSA.ResetSimulation.Spin.Defs

import Silmaril.Proofs.SSA.ResetSimulation.Spin

/-! A client of the public simulation theorem on Neel Krishnaswami’s standard heap. -/

public section

namespace SSA.ResetSimulation.Spin

open Nom Ref SSA.Std BaseStructure Silmaril.SSA.FixIgnores HeapExample Spin

variable {N : Type} [DecidableEq N] [Infinite N]

/-- The back edge resets the cell. A second reset is idempotent. -/
theorem premise (sg : Specs (model N)) :
    Der sg (HeapTypicality.effects N) (.eqLab (.prod invariant invariant)
      (onBack owns repeatRound) (hv owns (onBack owns repeatRound)) invariant) :=
  Proofs.premise sg

/-- The original fix-ignores equation for a loop with no reset prefix. -/
theorem equation :
    Der (Cell.signature N) (HeapTypicality.effects N)
      (.eqLab invariant (.fix .stoup repeatRound) (hv owns (.fix .stoup repeatRound)) invariant) :=
  Proofs.equation

/-- The original body takes its own back edge forever, on every input. -/
theorem diverges (γ : (model N).env ctx) (x : (model N).ty flag) (w : Heap N) :
    (model N).M.Diverges ((RTm.fix .stoup repeatRound).den γ x) w :=
  Proofs.diverges γ x w

/-- The reset back edge has multiple outcomes even modulo name restriction. -/
theorem nondeterministic (γ : (model N).env ctx) (n : ℕ) :
    ¬ (model N).M.OneOut ((onBack owns repeatRound).den γ (.inl .unit)) (HeapExample.cell (addr γ) n) :=
  Proofs.nondeterministic γ n

/-- No sound effect annotation makes the original reset a deterministic simulator. -/
theorem no_det_entry {m : Mode} {φ : Fx}
    (h : ValidLab m ((invariant (𝔸 := N)).set Fx.one) (entry owns) (invariant.set φ)) :
    ¬ φ.det :=
  Proofs.no_det_entry h

end SSA.ResetSimulation.Spin
