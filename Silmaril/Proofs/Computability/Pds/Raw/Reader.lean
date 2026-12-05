module

public import Silmaril.Computability.Pds.Raw.Reader
public import Silmaril.Computability.Pds.Grammar.Thms
import Silmaril.Proofs.Computability.Pds.Grammar

public section

namespace Silmaril.Proofs.Computability.Pds.Raw

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Raw

/-- A successful raw parse writes exactly the consumed canonical query prefix, leaves the
unconsumed trailer on input, and stops at the continuation label. -/
theorem rawPrefix_run {bs rest : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, rest)) :
    RunsTo rawProgram (costQueryB t)
      (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      (cfg .start QLbl.done rest (encQueryB t).reverse noCtr) := by
  have he : fQuery.entry = QLbl.lst ListSite.states LPos.l1 := by rfl
  have hx : fQuery.exit = QLbl.done := by rfl
  rw [← fQuery_cost]
  simpa [he, hx, encQueryB] using
    (fQuery_valid_of rawReadsQuery).run t bs rest [] noCtr h (by intro d hd; rfl)

/-- The raw parser's successful run is bounded by the consumed prefix length. -/
theorem rawPrefix_bound {bs rest : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, rest)) :
    ∃ j, j ≤ 2 * (encQueryB t).length ∧
      RunsTo rawProgram j
        (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (cfg .start QLbl.done rest (encQueryB t).reverse noCtr) := by
  refine ⟨costQueryB t, (fQuery_valid_of rawReadsQuery).cost_le t, ?_⟩
  exact rawPrefix_run h

/-- The first concrete record-writing handoff. The parser has consumed only the declared-state
field, so its output is that canonical serialized record and the next fields remain on input. -/
theorem rawStates_run {states : List (Nat ⊕ Nat)} {bs rest : List Bool}
    (h : fQStates.spec bs = some (states, rest)) :
    RunsTo rawProgram (fQStates.cost states)
      (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      (cfg .start (QLbl.lst ListSite.letters LPos.l1) rest
        (fQStates.enc states).reverse noCtr) := by
  have he : fQStates.entry = QLbl.lst ListSite.states LPos.l1 := by rfl
  have hx : fQStates.exit = QLbl.lst ListSite.letters LPos.l1 := by rfl
  rw [← he, ← hx]
  simpa using
    (Silmaril.Proofs.Computability.Pds.Grammar.fQStates_valid rawReadsQuery).run states bs rest [] noCtr h
      (by intro d hd; rfl)

/-- The state-record handoff is bounded by twice the serialized record length. -/
theorem rawStates_bound {states : List (Nat ⊕ Nat)} {bs rest : List Bool}
    (h : fQStates.spec bs = some (states, rest)) :
    ∃ j, j ≤ 2 * (fQStates.enc states).length ∧
      RunsTo rawProgram j
        (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (cfg .start (QLbl.lst ListSite.letters LPos.l1) rest
          (fQStates.enc states).reverse noCtr) := by
  refine ⟨fQStates.cost states,
    (Silmaril.Proofs.Computability.Pds.Grammar.fQStates_valid rawReadsQuery).cost_le states, ?_⟩
  exact rawStates_run h

end Silmaril.Proofs.Computability.Pds.Raw

end
