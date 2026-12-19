module

public import Silmaril.Proofs.SSA.SchedulerRecords.Observable
public import Silmaril.SSA.WitnessCuts.Clients.Thms
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.SSA.RuleCorrespondence.Heap
import Silmaril.SSA.RuleCorrespondence.Labels
import Silmaril.SSA.HandlerChains.Thms
import Silmaril.Proofs.SSA.SchedulerRecords.Heap

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Proofs
open Ref SSA.Std ReturningRecords.Scheduler Nom
open Silmaril.SSA.AssertionCompleteness (realize)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N

open BasePreservation.Escape RecordSaturation ReturningRecords
variable {L : LTyR (model N) Γ l} {M U : LTyR (model N) Γ k}
  {s t : Lbl sig Γ l k} {Y : sig.Ty} {B : LTyR (model N) (Y :: Γ) k}
open RuleCorrespondence WitnessCuts
local notation "H" => Der (baseSpecs N) (HeapTypicality.effects N)

theorem unframed (h : EqLab L (realize I s) (realize I t) M) : Bare M s t :=
  fun γ x w hw => h.2.2 γ x w hw _ w (SepAlg.join_emp w)

theorem observable_meet (ok : Observable (M.meet U) s t)
    (d : Proven (.eqLab L (realize I s) (realize I t) M))
    (h : Proven (.eqLab L (realize I s) (realize I t) U)) :
    Proven (.eqLab L (realize I s) (realize I t) (M.meet U)) := by
  obtain ⟨a, c⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  obtain ⟨u, v⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) h
  exact reconstruct ok (BaseRecordEquality.set_none_meet M U ▸ a.meet u)
    (BaseRecordEquality.set_none_meet M U ▸ c.meet v) (unframed (label_meet_iff.mpr ⟨sound d, sound h⟩))

theorem observable_ex (ok : Observable B.ex s t)
    (d : Proven (.eqLab L.wk (realize I s).wk (realize I t).wk B)) :
    Proven (.eqLab L (realize I s) (realize I t) B.ex) := by
  obtain ⟨a, c⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  exact reconstruct ok (hide_grades B ▸ a.exLab) (hide_grades B ▸ c.exLab)
    (unframed (label_ex_iff.mpr (sound d)))

theorem of_valid (ok : Observable M s t)
    (hs : Nonallocating (realize I s)) (ht : Nonallocating (realize I t))
    (e : EqLab L (realize I s) (realize I t) M) :
    Proven (.eqLab L (realize I s) (realize I t) M) :=
  reconstruct ok ((Fits.of_typ (validLab_none_iff.mp e.1)).typing hs)
    ((Fits.of_typ (validLab_none_iff.mp e.2.1)).typing ht) (unframed e)

theorem heap_meet (ok : Observable (M.meet U) s t)
    (hs : Nonallocating (realize I s)) (ht : Nonallocating (realize I t))
    (d : H (.eqLab L (realize I s) (realize I t) M))
    (h : H (.eqLab L (realize I s) (realize I t) U)) :
    H (.eqLab L (realize I s) (realize I t) (M.meet U)) :=
  HandlerChains.extend (baseSpecs N) (of_valid ok hs ht (label_meet_iff.mpr ⟨base_sound d, base_sound h⟩))

theorem heap_ex (ok : Observable B.ex s t)
    (hs : Nonallocating (realize I s)) (ht : Nonallocating (realize I t))
    (d : H (.eqLab L.wk (realize I s).wk (realize I t).wk B)) :
    H (.eqLab L (realize I s) (realize I t) B.ex) :=
  HandlerChains.extend (baseSpecs N) (of_valid ok hs ht (label_ex_iff.mpr (base_sound d)))

end SSA.SchedulerRecords.Proofs
