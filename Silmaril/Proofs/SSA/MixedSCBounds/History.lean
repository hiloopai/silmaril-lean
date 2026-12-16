module

public import Silmaril.SSA.MixedSCBounds.History.Defs

public section
namespace Silmaril.Proofs.SSA.MixedSCBounds
open Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
variable {𝔸 : Type}

theorem lastHeap_logs (m : Mem 𝔸) : lastHeap (logs m) = erase m := by
  apply Heap.ext_val
  funext l
  simp only [lastHeap, logs, erase, Option.map_map]
  rfl

theorem logs_smul (π : FinPerm 𝔸) (m : Mem 𝔸) : logs (π • m) = π • logs m := by
  apply FMap.ext_val
  funext l
  simp only [logs, FMap.smul_val]
  cases m.val (π⁻¹ l) with
  | none => rfl
  | some h =>
    change some (Excl.mk (Trail.ofHist (π • h.val))) = some (Excl.mk (π • Trail.ofHist h.val))
    rw [trail_smul]

variable [DecidableEq 𝔸]

theorem logs_insert (m : Mem 𝔸) (l : 𝔸) (h : Hist 𝔸) :
    logs (m.insert l ⟨h⟩) = (logs m).insert l ⟨Trail.ofHist h⟩ := by
  apply FMap.ext_val
  funext x
  simp only [logs, FMap.val_insert]
  split <;> rfl

theorem logs_remove (m : Mem 𝔸) (l : 𝔸) : logs (m.erase l) = (logs m).erase l := by
  apply FMap.ext_val
  funext x
  simp only [logs, FMap.val_erase]
  split <;> rfl

end Silmaril.Proofs.SSA.MixedSCBounds
