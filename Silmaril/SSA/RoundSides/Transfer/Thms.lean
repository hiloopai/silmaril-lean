module

public import Silmaril.SSA.RoundSides.Transfer.Defs
import Silmaril.Proofs.SSA.RoundSides.Transfer.Fit
import Silmaril.Proofs.SSA.RoundSides.Transfer.Names
import Silmaril.Proofs.SSA.RoundSides.Transfer.Run

/-! The scope of (X-one) in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides.Transfer

/-- The observer learns names only from the cut and its recorded actions. -/
theorem visible : PoolScripts.Visible script cut := Proofs.visible

/-- The initial configuration and observer are named at the cut. -/
theorem known : Known (script.test cut) cut start (script.atPos cut 0) := Proofs.known

/-- The parent's handle and observer's run token together match the donor entry. -/
theorem fits : Fits Std.Fml.sem start (script.frame 0) := ⟨_, Proofs.initial_fit⟩

/-- On a native run the selected parent acquires a key freshly created by the observer. -/
theorem transfer :
    ∃ es t, Path machine Std.Fml.sem (script.test cut) (cut, start, script.atPos cut 0) es t ∧
      track (Sides.start {0}) es = ⟨{0, 3}, {3}, {2}⟩ ∧
      t.2.1.pool.val 0 = some (Tree.ret .unit, keyPart) ∧ 2 ∈ keys keyPart :=
  Proofs.transfer

/-- A reachable result belongs to the child. No root postcondition can make that state valid. -/
theorem child_result :
    ∃ t, (sys machine Std.Fml.sem (script.test cut)).Reach (cut, start, script.atPos cut 0) t ∧
      t.2.1.out.val 3 = some (.unit, dataPart) ∧
      ∀ Post Sp, ¬ OkAt machine Std.Fml.sem Post Sp 0 t.1 t.2.1 :=
  Proofs.child_result

end SSA.Pool.RoundSides.Transfer

namespace SSA.SC.Pool.RoundSides.Transfer
export _root_.SSA.Pool.RoundSides.Transfer (cut parent donor start script dataPart keyPart visible known fits
  transfer child_result)
end SSA.SC.Pool.RoundSides.Transfer
