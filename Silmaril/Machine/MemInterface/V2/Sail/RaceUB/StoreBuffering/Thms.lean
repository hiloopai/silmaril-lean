module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering.Boundary

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering

open Silmaril.X86.MemoryModel.Tso
open While (Thread)

/-- Each of the two bytes has one writer, on every control prefix.
This rules out a WW fault independently of the choice of memory model. -/
theorem no_ww_fault {S : Type} (step : S → XEvent Thread → S → Prop) (s : S) :
    ¬ Fault scheduler.schedule Action.mem .writesOnly step start s :=
  Proofs.no_ww_fault step s

/-- Hiding the entire schedule except the returned bytes still separates the models. -/
theorem ww_forbidden : [0, 0] ∉ outcomes .writesOnly :=
  Proofs.ww_forbidden

theorem ra_allowed : [0, 0] ∈ raOutcomes :=
  RA.Litmus.tso_subset_sb _ Sail.StoreBuffering.tso_allowed

/-- Write/write UB alone cannot simulate RA when other accesses behave as SC. -/
theorem ra_not_subset_sc_ww : ¬ raOutcomes ⊆ outcomes .writesOnly :=
  fun h => ww_forbidden (h ra_allowed)

/-- An SC-reachable read/write conflict makes this initial program undefined. -/
theorem conflict_fault : Fault scheduler.schedule Action.mem .conflict SCStep start Litmus.zeroMem :=
  Proofs.conflict_fault

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.StoreBuffering
