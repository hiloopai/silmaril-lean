module

public import Silmaril.SSA.Refinement.Observations.Examples.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms

/-! A loop with arbitrarily many silent rounds in Neel Krishnaswami’s counter model. -/

@[expose] public section

namespace SSA.Refinement.Context.Countdown

open Pool Machine.DetCounter Observations.Examples

/-- Each restart is a pure return. At zero the thread requests an unavailable token. -/
noncomputable def body : ℕ → Tree (thrSigF ℕ PUnit sig).R (PUnit ⊕ ℕ)
  | 0 => Tree.node ⟨.inl .take, PUnit.unit⟩ (fun _ => ⊥)
  | n + 1 => Tree.ret (.inr n)

/-- Joint deadlock with a live thread at the fitting, idle counter start. -/
def stuck (c : Program) : Prop :=
  StuckAt (mach ℕ) sem idle {0, 1} (Cfg.one Tbl.nil 0 c owned none) .unit .unit

end SSA.Refinement.Context.Countdown
