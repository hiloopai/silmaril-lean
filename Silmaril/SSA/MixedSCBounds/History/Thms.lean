module

public import Silmaril.SSA.MixedSCBounds.History.Defs
import Silmaril.Proofs.SSA.MixedSCBounds.History

public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV
variable {𝔸 : Type}

theorem lastHeap_logs (m : Mem 𝔸) : lastHeap (logs m) = erase m :=
  Proofs.SSA.MixedSCBounds.lastHeap_logs m

theorem logs_smul (π : FinPerm 𝔸) (m : Mem 𝔸) : logs (π • m) = π • logs m :=
  Proofs.SSA.MixedSCBounds.logs_smul π m

variable [DecidableEq 𝔸]

theorem logs_insert (m : Mem 𝔸) (l : 𝔸) (h : Hist 𝔸) :
    logs (m.insert l ⟨h⟩) = (logs m).insert l ⟨Trail.ofHist h⟩ :=
  Proofs.SSA.MixedSCBounds.logs_insert m l h

theorem logs_remove (m : Mem 𝔸) (l : 𝔸) : logs (m.erase l) = (logs m).erase l :=
  Proofs.SSA.MixedSCBounds.logs_remove m l

theorem logs_wr (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    logs (wr m l t ht v V) = (logs m).insert l ⟨Trail.one v⟩ := by
  rw [wr, logs_insert, trail_one]

theorem supp_logs [Infinite 𝔸] (m : Mem 𝔸) : supp (𝔸 := 𝔸) (logs m) ⊆ supp m :=
  supp_map_subset logs logs_smul m

end Silmaril.SSA.MixedSCBounds
