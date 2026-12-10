module

public import Silmaril.Computability.Pds.Work.Thms

/-!
# The integrated machine: decode a query, then check the root scope

[The grammar compiler](../Grammar/Defs.lean) gave a machine that reads the encoded query;
[the work stacks](../Work/Defs.lean) gave the operations a semantic check needs and a
standalone validator for one conjunct. This module puts them in **one** `Turing.FinTM2`:

```
intLang bs = true  ↔  specQuery bs = some (t, []) ∧ (toQuery t).queryState ∈ (toQuery t).states
```

— syntactically complete query encodings whose queried state is among the declared states.

## How it is wired

The decoder's own program, with three local changes and one new traversal:

* **teed at two labels.** At `QLbl.tag .qs .p2` and `QLbl.num .qn .p2` — the queried state's
  tag pair and its number — the statements are the *tallying* ones, so reading that field also
  leaves its tag on `keyTag` and its index on `key`. Nothing else about the decoder changes:
  the control flow, the echoed output and the remaining fields are exactly as before, and
  every other field's validity is the compiler's own, re-applied here.
* **a completeness check and a restore at the finish.** `QLbl.done` pops the input once —
  anything left over **rejects**, which is `Encode.decQuery`'s own requirement — and then
  `QLbl.val .rst` moves the echoed encoding back onto the input stack in its original order.
* **a second traversal** over the reserved `QLbl.val` labels: the declared-states list is
  re-read, each item compared against the key by [the work stacks'](../Work/Defs.lean) scan,
  whatever input remains is echoed onto the output stack — so the output holds the whole
  encoding again — and the flag decides.

The scan is not re-proved: `Work.ScanSite`/`Work.ScanOk` is the field-routing interface, and
`intSite` is this machine's instance of it — the same loop an edge or rule scan will use.

## What is available afterwards

On an accepted input the machine halts with the input stack empty, the output stack holding
the encoding reversed, and all counters empty but the flag. `Thms.intReader_format` records
that, so a further conjunct can be appended at the verdict: restore once more and scan another
field.

**This is one conjunct, not validation.** `Query.wellFormed` and the solver's side conditions
are strictly stronger, and nothing here decides reachability. See
[docs/projects/computability/pds-integrate.md](../../../../docs/projects/computability/pds-integrate.md).
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Integrate

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Turing

/-! ## The program -/

/-- **The integrated machine's program**: the decoder, teed at the queried state, with a
completeness check, a restore and a validating traversal. -/
def intProgram : QLbl → TM2.Stmt alph QLbl St
  | .tag TagSite.qs NPos.p2 =>
      tagSecondTally .keyTag (QLbl.num .qn .p1) (QLbl.num .qn .p1)
  | .num NumSite.qn NPos.p2 =>
      numSecondCtr .key (QLbl.num .qn .p1) (numCont .qn)
  | .done => inputDoneStmt (QLbl.val .rst)
  | .val .rst => restoreStmt (QLbl.val .rst) (QLbl.val .sl1)
  | .val .sl1 => pairFirst (QLbl.val .sl2)
  | .val .sl2 => numSecondCtr .c0 (QLbl.val .sl1) (QLbl.val .sloop)
  | .val .sloop => loopCtr .c0 (QLbl.val .it1) (QLbl.val .fin)
  | .val .it1 => pairFirst (QLbl.val .it2)
  | .val .it2 => tagSecondTally .itemTag (QLbl.val .in1) (QLbl.val .in1)
  | .val .in1 => pairFirst (QLbl.val .in2)
  | .val .in2 => numSecondCtr .item (QLbl.val .in1) (QLbl.val .dupK)
  | .val .dupK => dupStmt .key .aux .bak (QLbl.val .dupK) (QLbl.val .dupKT)
  | .val .dupKT => dupStmt .keyTag .auxTag .bakTag (QLbl.val .dupKT) (QLbl.val .rstK)
  | .val .rstK => copyStmt .bak .key (QLbl.val .rstK) (QLbl.val .rstKT)
  | .val .rstKT => copyStmt .bakTag .keyTag (QLbl.val .rstKT) (QLbl.val .eqI)
  | .val .eqI => eqStmt .item .aux (QLbl.val .eqI) (QLbl.val .eqT) (QLbl.val .clrI)
  | .val .eqT => eqStmt .itemTag .auxTag (QLbl.val .eqT) (QLbl.val .setF) (QLbl.val .clrI)
  | .val .setF => setFlagStmt (QLbl.val .clrI)
  | .val .clrI => clearStmt .item (QLbl.val .clrI) (QLbl.val .clrA)
  | .val .clrA => clearStmt .aux (QLbl.val .clrA) (QLbl.val .clrIT)
  | .val .clrIT => clearStmt .itemTag (QLbl.val .clrIT) (QLbl.val .clrAT)
  | .val .clrAT => clearStmt .auxTag (QLbl.val .clrAT) (QLbl.val .sloop)
  | .val .fin => shiftStmt (QLbl.val .fin) (QLbl.val .verdict)
  | .val .verdict => flagStmt
  | l => queryProgram l

/-- **The integrated machine.** Its input alphabet is `Bool`, so `Turing.initList` starts it
directly. -/
def intReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := QLbl
  main := .lst ListSite.states LPos.l1
  σ := St
  initialState := .start
  m := intProgram

/-- This machine's instance of the scan interface. -/
def intSite : ScanSite QLbl where
  sloop := .val .sloop
  it1 := .val .it1
  it2 := .val .it2
  in1 := .val .in1
  in2 := .val .in2
  dupK := .val .dupK
  dupKT := .val .dupKT
  rstK := .val .rstK
  rstKT := .val .rstKT
  eqI := .val .eqI
  eqT := .val .eqT
  setF := .val .setF
  clrI := .val .clrI
  clrA := .val .clrA
  clrIT := .val .clrIT
  clrAT := .val .clrAT
  fin := .val .fin

/-! ## The language and the bound -/

/-- **The integrated language**: a complete query encoding whose queried state is one of the
declared states. -/
def intLang (bs : List Bool) : Bool :=
  match specQuery bs with
  | some (t, []) => decide ((toQuery t).queryState ∈ (toQuery t).states)
  | _ => false

/-- The machine's transition bound: quadratic in the input length — two traversals of the
encoding plus a comparison per declared state. -/
def intBound (L : Nat) : Nat := (L + 4) * (10 * L + 60)

end Silmaril.Computability.Pds.Integrate
