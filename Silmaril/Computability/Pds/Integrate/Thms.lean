module

public import Silmaril.Computability.Pds.Integrate.Defs
import Silmaril.Proofs.Computability.Pds.Integrate

public section

namespace Silmaril.Computability.Pds.Integrate

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Turing

/-! ## The decoder's fields, re-used

Only the queried state's two labels and the finish were changed, so every other field of
[the compiler's](../Grammar/Defs.lean) grammar is valid here by its own combinator — each
label hypothesis `rfl`. -/

theorem iStates_valid : Valid intProgram fQStates :=
  Proofs.Computability.Pds.Integrate.iStates_valid

theorem iLetters_valid : Valid intProgram fQLetters :=
  Proofs.Computability.Pds.Integrate.iLetters_valid

theorem iRules_valid : Valid intProgram fQRules :=
  Proofs.Computability.Pds.Integrate.iRules_valid

theorem iEdges_valid : Valid intProgram fQEdges :=
  Proofs.Computability.Pds.Integrate.iEdges_valid

theorem iFinal_valid : Valid intProgram fQFinal :=
  Proofs.Computability.Pds.Integrate.iFinal_valid

theorem iStack_valid : Valid intProgram fQStack :=
  Proofs.Computability.Pds.Integrate.iStack_valid

/-- **The scan interface, instantiated.** The membership loop of
[the work stacks](../Work/Defs.lean) is not re-proved: this machine carries a scan site, and
`Work.scan_run_at` applies. The same instance is what an edge or rule scan will provide. -/
theorem intSite_ok : ScanOk intProgram intSite :=
  Proofs.Computability.Pds.Integrate.intSite_ok

/-! ## The teed field, and the two traversals -/

/-- The queried state read with the tallying statements: its tag lands on `keyTag`, its index
on `key`, and control continues to the stack field exactly as the decoder's own program
does. -/
theorem iQState_run (x : Nat ⊕ Nat) (bs o : List Bool) :
    RunsTo intProgram (2 * idxOf x + 4)
      (cfg .start (QLbl.tag TagSite.qs NPos.p1) (encStateB x ++ bs) o noCtr)
      (cfg .start (QLbl.lst ListSite.stack LPos.l1) bs ((encStateB x).reverse ++ o)
        (wkey noCtr x 0 0)) :=
  Proofs.Computability.Pds.Integrate.iQState_run x bs o

/-- **Pass one.** On a parse — complete or not — the seven fields are read, the queried
state's tag and index are tallied onto the key stacks, the echoed output is the consumed bits
reversed, and control reaches the finish label with the suffix unread. -/
theorem pass1_run {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) :
    ∃ (j : Nat) (pre : List Bool), j ≤ 2 * pre.length ∧ bs = pre ++ rest ∧
      2 * idxOf (toQuery t).queryState + 4 ≤ pre.length ∧
      RunsTo intProgram j
        (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (cfg .start QLbl.done rest pre.reverse (wkey noCtr (toQuery t).queryState 0 0)) :=
  Proofs.Computability.Pds.Integrate.pass1_run h

/-- **Pass one's failures**: if the query does not parse, some field fails and the machine
halts in `reject`, within a bound linear in the input. -/
theorem pass1_fail {bs : List Bool} (h : specQuery bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit), j ≤ 16 * bs.length + 8 ∧
      RunsTo intProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (hlt .reject bs' o' cs') :=
  Proofs.Computability.Pds.Integrate.pass1_fail h

/-- **The two traversals.** On a complete encoding the machine decodes, checks the input is
exhausted, restores it, scans the declared states against the queried one, and arrives at the
verdict with the whole encoding reversed on the output stack, the input empty, the key intact
and the flag holding the number of matches. -/
theorem pass2_run {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∃ (j : Nat), j + 1 ≤ intBound bs.length ∧
      RunsTo intProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (cfg .start (QLbl.val VPos.verdict) [] bs.reverse
          (wkey noCtr (toQuery t).queryState
            (0 + countMatches (toQuery t).queryState ((toQuery t).states)) 0)) :=
  Proofs.Computability.Pds.Integrate.pass2_run h

/-! ## The decision -/

/-- **The integrated machine decides the root scope of a complete query.** On **every** bit
string it halts within `intBound |bits|` transitions — quadratic in the input length — and
accepts **iff** the bits are a syntactically complete query encoding whose queried state is
one of the declared states.

Three rejections are distinguished by where they happen: a malformed encoding fails inside a
field (`pass1_fail`), trailing input fails at the finish — which is `Encode.decQuery`'s own
completeness requirement — and a complete encoding whose queried state is undeclared runs both
traversals and fails at the verdict. -/
theorem intReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ intBound bs.length ∧
      runSteps intProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        = some c ∧
      Halted intProgram c ∧ (accepts c = true ↔ intLang bs = true) :=
  Proofs.Computability.Pds.Integrate.intReader_decides bs

/-- **The format a further validator pass receives.** On an accepted input the machine halts
with the input stack empty, the whole encoding reversed on the output stack — so one more
`Work.restoreStmt` replays it — the queried state still tallied on the key stacks, and every
other work stack empty but the flag. -/
theorem intReader_format {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (hin : (toQuery t).queryState ∈ (toQuery t).states) :
    ∃ (j : Nat) (cs : Ctr → List Unit), j ≤ intBound bs.length ∧
      runSteps intProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        = some (hlt .accept [] bs.reverse cs) ∧
      cs Ctr.key = List.replicate (idxOf (toQuery t).queryState) () ∧
      cs Ctr.keyTag = List.replicate (tagOf (toQuery t).queryState) () ∧
      ∀ d, d ≠ Ctr.key → d ≠ Ctr.keyTag → d ≠ Ctr.flag → cs d = [] :=
  Proofs.Computability.Pds.Integrate.intReader_format h hin

/-- The declared-states field, as the second traversal sees it. -/
theorem states_decomp {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) :
    ∃ r1 : List Bool, bs = encNum ((toQuery t).states).length ++
      (elemsBitsOf ((toQuery t).states) ++ r1) :=
  Proofs.Computability.Pds.Integrate.states_decomp h

end Silmaril.Computability.Pds.Integrate
