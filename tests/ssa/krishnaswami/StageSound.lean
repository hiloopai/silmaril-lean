module

import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageSound.Thms
import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Cases.Thms

/-!
Using Neel Krishnaswami's stage instance with the CAS postcondition.
See `docs/ssa/ssa-v2/krishnaswami-stage-sound.md`.
-/

namespace SSA.Designated.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- The shared-allocation side condition holds for every family of the instance.
example (Q : Counting.IFam 𝔸) :
    ((aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul).sp (.inr .allocAt)).side Q :=
  iapp_precise Q

-- Satisfiability alone implies that a failed comparison on the counter returns a number.
example (q : ℚ) (l : 𝔸) (w w' y : Val 𝔸)
    (p : LPart 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (Counting.IFml 𝔸))
    (hp : p ∈ ((aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul).sp (.inr .cas)).post
      ⟨q, .counter⟩ (l, w, w') .unit (.inl y)) : ∃ n, y = .num n := by
  apply casSpec_failure_fact (T := iThr 𝔸) (P := fun z => ∃ n, z = .num n)
    Counting.iapp_smul ⟨q, .counter⟩ l w w' p _ hp
  intro z part h
  cases z with
  | num n => exact ⟨n, rfl⟩
  | name a => exact False.elim h

-- The earlier formula interpretation on histories and views is recovered pointwise.
example (φ : Counting.IFml 𝔸) (V : RA.View 𝔸) :
    (erasure 𝔸 (Counting.IFam 𝔸)).semUp isemW φ V = Counting.isem φ V := by
  rw [semUp_isemW]

#check CDerOn.reg_valid_stage
#check CDerOn.lab_valid_stage
#check CDerOn.reg_valid_inst
#check CDerOn.lab_valid_inst

end SSA.Designated.RAV.Atomic
