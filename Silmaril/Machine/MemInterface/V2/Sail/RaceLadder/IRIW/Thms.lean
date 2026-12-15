module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.Control
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.RA
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.TSO
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.IRIW.UB

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW

open Silmaril.X86.MemoryModel.Tso

/-- Each distinct address has at most one writer on *any* offered prefix. -/
theorem no_ww_fault (b : Model) (m : Mem) : ¬ Fault b .writesOnly (program address) start m :=
  Proofs.no_ww_fault b m

/-- The concrete global word yields the split result. -/
theorem ra_allowed : ∃ q u, Runs .ra (program address) start q Litmus.zeroMem word u ∧
    done q ∧ (q.regs false, q.regs true) = splitResult :=
  Proofs.ra_allowed

/-- Excludes the register values alone on every schedule, even before drainage. -/
theorem tso_forbidden {es : List (XEvent Thread)} {q : State} {v : XState Thread}
    (h : Visible.Runs ((program address).run Control.tso XFlush)
      (start, xembed Litmus.zeroMem) es (q, v)) : (q.regs false, q.regs true) ≠ splitResult :=
  Proofs.tso_forbidden h

theorem split_ra : splitResult ∈ results (Runs .ra (program address) start) := by
  obtain ⟨q, u, h⟩ := ra_allowed
  exact ⟨q, word, u, h⟩

theorem split_not_tso : splitResult ∉ results (Runs .tso (program address) start) := by
  rintro ⟨_, _, _, h, _, eq⟩
  exact tso_forbidden h eq

theorem tso_lt_ra :
    results (Runs .tso (program address) start) ⊂ results (Runs .ra (program address) start) :=
  ⟨outcomes_mono tso_to_ra, fun h => split_not_tso (h split_ra)⟩

theorem ww_eq_base (b : Model) :
    results (Checked b .writesOnly (program address) start) =
      results (Runs b (program address) start) :=
  Set.Subset.antisymm (outcomes_mono fun h => (checked_iff_of_no_fault (no_ww_fault b Litmus.zeroMem)).mp h)
    (outcomes_mono base_to_checked)

theorem ww_tso_lt_ww_ra :
    results (Checked .tso .writesOnly (program address) start) ⊂
      results (Checked .ra .writesOnly (program address) start) := by
  rw [ww_eq_base, ww_eq_base]
  exact tso_lt_ra

/-- WW-only UB under TSO still excludes an outcome of ordinary RA. -/
theorem ra_not_subset_ww_tso :
    ¬ results (Runs .ra (program address) start) ⊆
      results (Checked .tso .writesOnly (program address) start) := by
  rw [ww_eq_base]
  exact fun h => split_not_tso (h split_ra)

/-- Even with aliasing, the initial bytes and all published bytes are binary. -/
theorem two_forbidden (b : Model) (addr : Bool → BitVec 64) :
    twoResult ∉ results (Runs b (program addr) start) :=
  Proofs.two_forbidden b addr

/-- The write to byte zero followed by the other thread's read triggers full UB. -/
theorem conflict_fault : Fault .sc .conflict (program address) start Litmus.zeroMem :=
  Proofs.conflict_fault

theorem two_full : twoResult ∈ results (RaceUB.Runs .conflict (program address) start) :=
  outcomes_mono (fun h => checked_sc_iff.mp h) (Proofs.two_of_fault conflict_fault)

theorem ww_ra_lt_conflict :
    results (Checked .ra .writesOnly (program address) start) ⊂
      results (RaceUB.Runs .conflict (program address) start) := by
  refine ⟨outcomes_mono checked_to_conflict, ?_⟩
  rw [ww_eq_base]
  exact fun h => two_forbidden .ra address (h two_full)

/-- Aliasing makes the two writers race even though both write the same byte value. -/
theorem aliased_fault (b : Model) : Fault b .writesOnly (program aliased) start Litmus.zeroMem :=
  Proofs.aliased_fault b

/-- WW-only UB can introduce outcomes absent even from ordinary RA. -/
theorem ww_not_subset_ra (b : Model) :
    ¬ results (Checked b .writesOnly (program aliased) start) ⊆
      results (Runs .ra (program aliased) start) :=
  fun h => two_forbidden .ra aliased (h (Proofs.two_of_fault (aliased_fault b)))

/-- All three vertical inclusions can be strict on completed register results. -/
theorem base_lt_ww (b : Model) :
    results (Runs b (program aliased) start) ⊂
      results (Checked b .writesOnly (program aliased) start) :=
  ⟨outcomes_mono base_to_checked, fun h => ww_not_subset_ra b (h.trans (outcomes_mono base_to_ra))⟩

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW
