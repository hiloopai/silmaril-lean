module

public import Silmaril.Machine.MemInterface.V2.Sail.BlockModels.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BlockModels.Observations
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.BlockModels.StoreBuffering

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.BlockModels

open Silmaril.X86.MemoryModel.Tso BlockBridge
open RaceLadder (Model Fault)
open RaceUB (Policy)

variable {T : Type} [DecidableEq T] (b : Model) (p : Policy)
  (q : T → Cursor) (m : Mem) (o : Outcome T)

/-- Agreement with per-thread LambdaSSA and a single execution of the chosen machine. -/
theorem base_iff : o ∈ base b q m ↔ evaluates q o.events o.values ∧ feasible b m o :=
  Proofs.base_iff b q m o

/-- A reachable fault releases *all* restrictions, including the SSA return
constraints. Otherwise the schedule and replies must admit an exact replay. -/
theorem checked_iff : o ∈ checked b p q m ↔ Fault b p program q m ∨
    (RaceUB.clean p [] (o.events.map RaceUB.Action.mem) = true ∧
      evaluates q o.events o.values ∧ feasible b m o) :=
  Proofs.checked_iff b p q m o

theorem sc_to_tso : base .sc q m ⊆ base .tso q m :=
  fun _ ⟨q', h, done⟩ => ⟨q', RaceLadder.sc_to_tso h, done⟩

theorem tso_to_ra : base .tso q m ⊆ base .ra q m :=
  fun _ ⟨q', h, done⟩ => ⟨q', RaceLadder.tso_to_ra h, done⟩

/-- Valid also for write/write-only UB when the baseline is unchanged. -/
theorem base_to_checked : base b q m ⊆ checked b p q m :=
  fun _ ⟨q', h, done⟩ => ⟨q', RaceLadder.base_to_checked h, done⟩

theorem checked_sc_to_tso : checked .sc p q m ⊆ checked .tso p q m :=
  fun _ ⟨q', h, done⟩ => ⟨q', RaceLadder.checked_sc_to_tso h, done⟩

theorem checked_tso_to_ra : checked .tso p q m ⊆ checked .ra p q m :=
  fun _ ⟨q', h, done⟩ => ⟨q', RaceLadder.checked_tso_to_ra h, done⟩

/-- SC as the defined baseline requires read/write conflicts too. -/
theorem ra_to_sc_conflict : base .ra q m ⊆ checked .sc .conflict q m :=
  fun _ ⟨q', h, done⟩ => ⟨q', RaceLadder.checked_sc_iff.mpr (RaceUB.of_ra h), done⟩

/-- This includes RA with write/write UB. -/
theorem checked_to_conflict : checked b p q m ⊆ checked .sc .conflict q m :=
  fun _ ⟨q', h, done⟩ =>
    ⟨q', RaceLadder.checked_sc_iff.mpr (RaceLadder.checked_to_conflict h), done⟩

theorem checked_drf (safe : ¬ Fault .sc .conflict program q m) :
    checked b p q m = base .sc q m := by
  ext o
  exact exists_congr fun _ => and_congr_left fun _ => RaceLadder.checked_iff_sc_of_no_conflict safe

theorem checked_eq_of_no_fault (safe : ¬ Fault b p program q m) :
    checked b p q m = base b q m := by
  ext o
  exact exists_congr fun _ => and_congr_left fun _ => RaceLadder.checked_iff_of_no_fault safe

/-- Absence of reachable SC conflict faults suffices for exact DRF–SC. -/
theorem drf (safe : ¬ Fault .sc .conflict program q m) :
    base .ra q m = base .sc q m :=
  Proofs.drf q m safe

/-- The two writers always target disjoint bytes, even on incomplete prefixes. -/
theorem sb_no_write_race : ¬ Fault b .writesOnly program SB.start m :=
  Proofs.sb_no_write_race b m

theorem sb_ra : sbOutcome ∈ base .ra SB.start Litmus.zeroMem :=
  tso_to_ra _ _ SB.tso_allowed

/-- Merely changing SC to allow write/write UB still forbids both zero returns. -/
theorem sb_sc_writesOnly (es : List (XEvent Bool)) (u : Mem) :
    ⟨es, SB.zeros, u⟩ ∉ checked .sc .writesOnly SB.start Litmus.zeroMem := by
  rw [checked_eq_of_no_fault _ _ _ _ (sb_no_write_race .sc Litmus.zeroMem)]
  exact fun h => SB.sc_forbidden ⟨es, u, h⟩

theorem ra_not_subset_sc_writesOnly :
    ¬ base .ra SB.start Litmus.zeroMem ⊆ checked .sc .writesOnly SB.start Litmus.zeroMem :=
  fun h => sb_sc_writesOnly _ _ (h sb_ra)

/-- This program really can fault under the conflict policy. -/
theorem sb_conflict_fault : Fault .sc .conflict program SB.start Litmus.zeroMem := by
  by_contra safe
  have h := (drf _ _ safe) ▸ sb_ra
  exact SB.sc_forbidden ⟨_, _, h⟩

end Silmaril.Machine.MemInterface.V2.Sail.BlockModels
