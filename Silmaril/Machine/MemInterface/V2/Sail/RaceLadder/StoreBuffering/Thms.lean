module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering

open Sail.StoreBuffering (program scOutcomes tsoOutcomes)

/-- One writer per byte keeps the original complete SC load outcomes. -/
theorem ww_sc : ww .sc = scOutcomes program := Proofs.ww_sc

/-- Exact agreement with the returning, drained TSO interpretation. -/
theorem ww_tso : ww .tso = tsoOutcomes program := Proofs.ww_tso

theorem ww_ra : ww .ra = RaceUB.StoreBuffering.raOutcomes := Proofs.ww_ra

/-- Two zero replies still separate the first two rungs under WW UB. -/
theorem ww_sc_lt_ww_tso : ww .sc ⊂ ww .tso := by
  rw [ww_sc, ww_tso]
  exact Sail.StoreBuffering.strict

/-- WW-only UB over SC does not cover all ordinary TSO outcomes. -/
theorem tso_not_subset_ww_sc : ¬ tsoOutcomes program ⊆ ww .sc := by
  rw [ww_sc]
  exact fun h => Sail.StoreBuffering.sc_forbidden (h Sail.StoreBuffering.tso_allowed)

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.StoreBuffering
