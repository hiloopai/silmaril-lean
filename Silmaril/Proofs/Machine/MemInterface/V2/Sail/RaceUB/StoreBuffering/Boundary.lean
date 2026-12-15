module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering.Defs
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Footprint.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering.Proofs

open V2.X86 Silmaril.X86.MemoryModel.Tso
open While (Thread)
open Sail.StoreBuffering (address branch loaded sc_forbidden tso_allowed)

private def owned (e : XEvent Thread) : Prop :=
  writes e = true → ∃ b, e = .store [b] (address b).toNat [1]

private theorem within_branch (b : Bool) :
    Footprint.Within owned [b] (ByteWhile.parallel (ByteWhile.x86 address) (branch b)) := by
  refine ⟨?_, ?_, trivial, trivial⟩
  · intro r e obs
    cases obs
    exact ⟨fun _ => ⟨b, rfl⟩, trivial⟩
  · intro r e obs
    cases obs
    exact ⟨fun h => by contradiction, trivial⟩

private theorem owner_unique (e f : XEvent Thread) (he : owned e) (hf : owned f)
    (hit : conflicts .writesOnly e f = true) : e.thread = f.thread := by
  obtain ⟨both, _⟩ := (conflicts_iff ..).mp hit
  obtain ⟨we, wf⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨b, rfl⟩ := he we
  obtain ⟨c, rfl⟩ := hf wf
  cases b <;> cases c <;> first | rfl | contradiction

theorem no_ww_fault {S : Type} (step : S → XEvent Thread → S → Prop) (s : S) :
    ¬ Fault scheduler.schedule Action.mem .writesOnly step start s :=
  Footprint.no_fault step s (show Footprint.Within owned [] start from
    ⟨within_branch false, within_branch true⟩) owner_unique

theorem ww_forbidden : [0, 0] ∉ outcomes .writesOnly := by
  rintro ⟨es, u, run, eq⟩
  exact sc_forbidden ((Observation.mem_instructions ..).mpr
    ⟨es, u, (runs_iff_of_no_fault (no_ww_fault SCStep Litmus.zeroMem)).mp run, trivial, eq⟩)

theorem conflict_fault : Fault scheduler.schedule Action.mem .conflict SCStep start Litmus.zeroMem := by
  have both := RA.Litmus.tso_subset_sb _ tso_allowed
  unfold RA.Litmus.sbOutcomes RA.outcomes at both
  obtain ⟨es, s, run, _, eq⟩ := (Observation.mem_instructions ..).mp both
  have ra : RA.Runs scheduler start .skip Litmus.zeroMem es (RA.finalMem s) := ⟨s, run, rfl⟩
  rcases of_ra ra with fault | ⟨hc, _, m, hm, _⟩
  · exact fault
  · exact (sc_forbidden ((Observation.mem_instructions ..).mpr
      ⟨es, m, (Visible.sc_iff ..).mpr ⟨hc, hm⟩, trivial, eq⟩)).elim

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering.Proofs
