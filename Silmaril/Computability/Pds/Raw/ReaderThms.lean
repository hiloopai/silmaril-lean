module

public import Silmaril.Computability.Pds.Raw.Reader
import Silmaril.Proofs.Computability.Pds.Raw.Reader

public section

namespace Silmaril.Computability.Pds.Raw

open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Stage

theorem rawPrefix_run {bs rest : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, rest)) :
    RunsTo rawProgram (costQueryB t)
      (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      (cfg .start QLbl.done rest (encQueryB t).reverse noCtr) :=
  Proofs.Computability.Pds.Raw.rawPrefix_run h

theorem rawPrefix_bound {bs rest : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, rest)) :
    ∃ j, j ≤ 2 * (encQueryB t).length ∧
      RunsTo rawProgram j
        (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (cfg .start QLbl.done rest (encQueryB t).reverse noCtr) :=
  Proofs.Computability.Pds.Raw.rawPrefix_bound h

theorem rawStates_run {states : List (Nat ⊕ Nat)} {bs rest : List Bool}
    (h : fQStates.spec bs = some (states, rest)) :
    RunsTo rawProgram (fQStates.cost states)
      (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      (cfg .start (QLbl.lst ListSite.letters LPos.l1) rest
        (fQStates.enc states).reverse noCtr) :=
  Proofs.Computability.Pds.Raw.rawStates_run h

theorem rawStates_bound {states : List (Nat ⊕ Nat)} {bs rest : List Bool}
    (h : fQStates.spec bs = some (states, rest)) :
    ∃ j, j ≤ 2 * (fQStates.enc states).length ∧
      RunsTo rawProgram j
        (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (cfg .start (QLbl.lst ListSite.letters LPos.l1) rest
          (fQStates.enc states).reverse noCtr) :=
  Proofs.Computability.Pds.Raw.rawStates_bound h

end Silmaril.Computability.Pds.Raw

end
