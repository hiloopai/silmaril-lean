module

public import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageInst.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_isemW_smul (π : FinPerm 𝔸) (φ : Counting.IFml 𝔸) (p : Part 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (Counting.IFml 𝔸))
    (hp : p ∈ isemW φ) : π • p ∈ isemW (π • φ) := by
  induction φ generalizing p with
  | bit c =>
    obtain ⟨b, hb, rfl⟩ := hp
    refine ⟨b, hb, ?_⟩
    rw [smul_ptW]
    rcases hb with rfl | rfl <;> rfl
  | pts c v =>
    obtain rfl : p = ptW c v := hp
    exact smul_ptW π c v
  | emp =>
    obtain rfl : p = emp := hp
    exact NomSepAlg.smul_emp π
  | bot => exact hp.elim
  | tok q k Q =>
    obtain ⟨c, hq, hQ, rfl⟩ := hp
    exact ⟨π • c, hq, by rw [ACell.smul_fam, hQ], smul_cellW π k c⟩
  | star A B ihA ihB =>
    obtain ⟨a, b, ha, hb, hj⟩ := hp
    exact ⟨π • a, π • b, ihA a ha, ihB b hb, NomSepAlg.join_smul π hj⟩

end Atomic

end RAV

end SSA.Designated
