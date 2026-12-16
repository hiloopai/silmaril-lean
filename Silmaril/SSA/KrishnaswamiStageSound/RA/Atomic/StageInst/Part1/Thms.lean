module

public import Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageSound.RA.Atomic.StageInst.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageInst.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV
open _root_.SSA.RAV.Atomic.Counting

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The meaning over states is equivariant. -/
theorem isemW_smul (π : FinPerm 𝔸) (φ : Counting.IFml 𝔸) (p : Part 𝔸 (StW 𝔸 (Counting.IFam 𝔸)) (Counting.IFml 𝔸))
    (hp : p ∈ isemW φ) : π • p ∈ isemW (π • φ) :=
  proof_isemW_smul π φ p hp

/-! ## The thread model, and the relation -/

variable (𝔸) in
/-- **The thread model of the instance**: the formulas `Counting.IFml 𝔸` with their meaning over the
states of the stage; every formula has the level `0`; the ids and the locks are names. -/
@[reducible] noncomputable def iThr : Ref.ThrModel (interp 𝔸 (Counting.IFam 𝔸)) thrDes where
  Fml := Counting.IFml 𝔸
  sem := isemW
  sem_smul := isemW_smul
  lvl := fun _ => 0
  lvl_smul := fun _ _ => rfl
  tidN := ⟨fun a => a, fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lckN := ⟨fun a => a, fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

instance : Nonempty (iThr 𝔸).Fml := ⟨Counting.IFml.emp⟩

variable (𝔸) in
/-- **The moded safety relation of the stage, at the instance.** -/
noncomputable def iSafety : _root_.SSA.Specified.Ref.Safety.Moded (iThr 𝔸) (aSpecs (iThr 𝔸) Counting.iapp Counting.iapp_smul) :=
  aSafety (iThr 𝔸) Counting.iapp Counting.iapp_smul

/-- A view is current for the part with one history exactly if it is above the view of the last
entry and has seen its timestamp. -/
theorem curC_hpt_iff {V : RA.View 𝔸} {c : 𝔸} {h : Hist 𝔸} :
    CurC V (hpt (Counting.IFam 𝔸) (Counting.IFml 𝔸) c h).1 ↔ h.lastVw ≤ V ∧ h.lastTs ≤ V.ts c :=
  ⟨fun hc => cur_single.1 hc.1, fun hh => curC_hpt (T := iThr 𝔸) hh.1 hh.2⟩

end Atomic

end RAV

end SSA.Designated
