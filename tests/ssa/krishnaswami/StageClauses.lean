module

import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Thms
import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Cases.Thms
import Silmaril.SSA.KrishnaswamiStageClauses.Conc.SoundRuns.Thms

/-!
Clients of Neel Krishnaswami's atomic stage and SC validity on runs.
See `docs/ssa/ssa-v2/krishnaswami-stage-clauses.md`.
-/

namespace SSA.Designated.RAV.Atomic
open Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.RAV.Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} (T : Ref.ThrModel (interp 𝔸 Fam) 𝒩) (app : Fam → Val 𝔸 → T.Fml)
  (he : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)

-- Specialize the packaged operation law at shared allocation and unsharing.
example : (aPart T app).OpXAt (allocAtSpec T app he) True :=
  (aSafetyPart T app he).op (.inr .allocAt)

example : (aPart T app).OpXAt (unshareSpec T app he) False :=
  (aSafetyPart T app he).op (.inr .unshare)

-- The total index still selects the partial safety relation.
example : ((aSafety T app he).rel .tot).toSafeRel = aPart T app := rfl

-- The family rules out a forbidden value. Recover the exclusion at a failed CAS.
example (a : TokAnn Fam) (l : 𝔸) (w w' y bad : Val 𝔸) (p : LPart 𝔸 (StW 𝔸 Fam) T.Fml)
    (excluded : T.sem (app a.fam bad) = ∅)
    (hp : p ∈ ((aSpecs T app he).sp (.inr .cas)).post a (l, w, w') .unit (.inl y)) :
    y ≠ w ∧ y ≠ bad := by
  refine ⟨((casSpec_post_failure_iff he a l w w' p y).mp hp).2.1, ?_⟩
  apply casSpec_failure_fact (P := fun z => z ≠ bad) he a l w w' p _ hp
  intro z r hr eq
  rw [eq, excluded] at hr
  exact hr

end SSA.Designated.RAV.Atomic

namespace SSA.Designated.Ref
open Nom SepAlg _root_.SSA.Designated.SC
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Es : EffSem I}

-- Supply the former run-soundness premise using locality.
example (hw : NomSepAlg.W1 𝔸 W) (hl : ∀ a, I.mach.LocalAct a) :
    (scRuns T).RoInvAt Es .part :=
  SafeRel.RoInv.toAt (scRuns_roInv hw hl) .part

#check SSA.Lockset.Ref.CDerOn.soundRuns
#check SSA.Lockset.Ref.CDerOn.soundRunsWithRo
#check SSA.Lockset.Ref.CDerOn.reg_validRuns_of_noRoInv
#check SSA.Lockset.Ref.CDerOn.lab_validRuns_with_roInv

end SSA.Designated.Ref
