module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering.Defs
import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Thms
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering.Proofs

open Silmaril.X86.MemoryModel.Tso
open RaceUB.StoreBuffering (scheduler start no_ww_fault)
open Sail.StoreBuffering (loaded program scOutcomes tsoOutcomes)

private theorem mem_ww (b : Model) (xs : List UInt8) :
    xs ∈ ww b ↔ ∃ es u, Runs b scheduler start .skip Litmus.zeroMem es u ∧ es.flatMap loaded = xs := by
  have safe : ¬ Fault b .writesOnly scheduler start Litmus.zeroMem := by
    cases b <;> exact no_ww_fault _ _
  constructor
  · rintro ⟨_, es, u, h, rfl, he⟩
    exact ⟨es, u, (checked_iff_of_no_fault safe).mp h, he⟩
  · rintro ⟨es, u, h, he⟩
    exact ⟨.skip, es, u, base_to_checked h, rfl, he⟩

theorem ww_sc : ww .sc = scOutcomes program := by
  ext xs
  rw [mem_ww, scOutcomes, Observation.mem_instructions]
  simp only [true_and]
  rfl

theorem ww_tso : ww .tso = tsoOutcomes program := by
  ext xs
  rw [mem_ww, tsoOutcomes, Observation.mem_instructions]
  constructor
  · rintro ⟨es, u, run, eq⟩
    exact ⟨es, xembed u, run, fun _ => rfl, eq⟩
  · rintro ⟨es, ⟨u, buf⟩, run, empty, eq⟩
    have : buf = fun _ => [] := funext empty
    subst buf
    exact ⟨es, u, run, eq⟩

theorem ww_ra : ww .ra = RaceUB.StoreBuffering.raOutcomes := by
  ext xs
  rw [mem_ww, RaceUB.StoreBuffering.raOutcomes, RA.Litmus.sbOutcomes, RA.outcomes,
    Observation.mem_instructions]
  constructor
  · rintro ⟨es, _, ⟨s, run, _⟩, eq⟩
    exact ⟨es, s, run, trivial, eq⟩
  · rintro ⟨es, s, run, _, eq⟩
    exact ⟨es, RA.finalMem s, ⟨s, run, rfl⟩, eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering.Proofs
