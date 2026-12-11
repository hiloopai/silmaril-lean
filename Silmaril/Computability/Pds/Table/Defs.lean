module

public import Silmaril.Computability.Pds.Work.Thms
public import Silmaril.Computability.Pds.Checker.Thms

/-!
# A query-table scan called from a field loop, and a repeated nested check

[The integrated machine](../Integrate/Defs.lean) checked **one** semantic condition on a
decoded query: the queried state is among the declared ones. One key, one scan, one verdict.
Every remaining conjunct of [the checker's](../Checker/Defs.lean) `valid` is a check **per
item of a list** — each rule's source, each rule's popped symbol, each edge's source and
obligations — so what is missing is not another key but a **scan that a field loop can call**:

```
                    ┌──────── the subject list's loop ────────┐
                    │  skip i items, read item i as the key   │
                    └───────────────────┬─────────────────────┘
                                        │  park the encoding
                    ┌───────────────────▼─────────────────────┐
                    │  restore · scan the declared states     │
                    │  flag := matches · key, table intact    │
                    └───────────────────┬─────────────────────┘
                                        │  no match ⇒ reject
                    ┌───────────────────▼─────────────────────┐
                    │  idx := idx + 1 · restore · next round  │
                    └─────────────────────────────────────────┘
```

`TblSite`/`TblOk` is that operation's interface and `Thms.table_scan_run` its theorem: from
**anywhere** in a traversal, with the key tallied on `key`/`keyTag`, the machine parks what is
left of the encoding, restores it, scans the declared-states table, and returns **to a
continuation** with

* the **key preserved**, so the same key can be compared against another table;
* the **encoding intact**, reversed on the output stack — the configuration a round starts in;
* `flag` increased by exactly the number of matches;
* **every other counter untouched** — in particular the round index, which is what lets the
  scan be called from inside a loop that is itself counting. The counter states are
  [`Work.wst`](../Work/Defs.lean) over an arbitrary base for exactly this reason.

## The machine

A **rescanning** loop over one site-indexed copy of the grammar's first three fields: round `i`
re-reads the declared states and letters, loads the rule count, skips `i` rules with the
compiled rule field, reads rule `i`'s source as the key, scans the table, rejects if it is not
there, and advances. The encoding is re-read from the start every round, so the transition
count is cubic in the input length — `tabBound` — and no further bookkeeping is needed.

Acceptance is `tabLang`: a **complete** query encoding (the decoder's own syntax check, with
the full-input policy) **every one of whose rules has a declared source state**.

**This is one conjunct, not validation.** A rule's popped symbol, its target locations, the
edges' sources, letters and obligation lists, the canonicality of those lists, the
deduplication of edges and the queried root are all still unchecked, and nothing here decides
reachability. See [docs/projects/computability/pds-table-scan.md](../../../../docs/projects/computability/pds-table-scan.md).
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Table

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Turing

/-! ## Two more statements -/

section Stmts

variable {Λ : Type}

/-- Record one tick on a counter and continue: the round index, advanced. -/
def pushStmt (d : Ctr) (cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.push (.ctr d) (fun _ => ()) (TM2.Stmt.goto fun _ => cont)

/-- **An empty counter rejects immediately**; a nonempty one continues to `cont`, one tick
lighter. On `flag` this is a round's membership verdict — which is why no failure counter is
needed — and on `keyTag` it is the test that a key is a **right** tag, which is
`Checker.edgeNoRoot` for one obligation. -/
def flagContOn (d : Ctr) (cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop (.ctr d)
    (fun _ v => match v with
      | none => .reject
      | some _ => .start)
    (TM2.Stmt.branch (fun s => s == .reject) TM2.Stmt.halt (TM2.Stmt.goto fun _ => cont))

/-- A round's membership verdict. -/
def flagContStmt (cont : Λ) : TM2.Stmt alph Λ St := flagContOn .flag cont

/-- **A nonempty counter rejects**; an empty one continues. This is `flagContOn`'s mirror: on a
countdown it says the countdown came out **exactly** even, which is how a lockstep walk checks
that its cursor reached the end of the list it was consuming. -/
def emptyContOn (d : Ctr) (cont : Λ) : TM2.Stmt alph Λ St :=
  TM2.Stmt.pop (.ctr d)
    (fun _ v => match v with
      | none => .start
      | some _ => .reject)
    (TM2.Stmt.branch (fun s => s == .reject) TM2.Stmt.halt (TM2.Stmt.goto fun _ => cont))

/-- Accept. -/
def acceptStmt : TM2.Stmt alph Λ St :=
  TM2.Stmt.load (fun _ => St.accept) TM2.Stmt.halt

end Stmts

/-! ## The scan, as an operation a field loop calls -/

/-- **The labels a table scan needs**, beyond [the comparison pipeline's](../Work/Defs.lean)
own: park the rest of the encoding, restore it, read the table's length prefix, and — once the
scan is done — park what it left unread and return to a continuation. -/
structure TblSite (Λ : Type) where
  /-- Park what is left of the input, so the whole encoding is on the output stack. -/
  park : Λ
  /-- Restore the encoding onto the input stack. -/
  rst2 : Λ
  /-- The table's length prefix, first bit. -/
  tl1 : Λ
  /-- The table's length prefix, second bit. -/
  tl2 : Λ
  /-- The comparison pipeline. -/
  scan : ScanSite Λ
  /-- Where the operation returns. -/
  cont : Λ

/-- **A machine implements a table scan**: every hypothesis is `rfl` for a program written as
the site dictates. -/
structure TblOk {Λ : Type} (M : Λ → TM2.Stmt alph Λ St) (site : TblSite Λ) : Prop where
  /-- The rest of the encoding is parked. -/
  hpark : M site.park = shiftStmt site.park site.rst2
  /-- The encoding is restored. -/
  hrst2 : M site.rst2 = restoreStmt site.rst2 site.tl1
  /-- The table's length prefix. -/
  htl1 : M site.tl1 = pairFirst site.tl2
  /-- The table's length prefix, counted. -/
  htl2 : M site.tl2 = numSecondCtr .c0 site.tl1 site.scan.sloop
  /-- The comparison pipeline. -/
  hscan : ScanOk M site.scan
  /-- What the scan left unread is parked, and the operation returns. -/
  hfin : M site.scan.fin = shiftStmt site.scan.fin site.cont

/-! ## Table selection

Which table a scan reads is **where it is in the encoding**: the declared states are the first
field, so the scan starts reading right after the restore, while the alphabet is the second, so
a prelude reads the states field first. That prelude is a parameter — a run from `pre` to the
table's length prefix — and the item reader is another, so the same operation scans a table of
serialized states and a table of bare unary numbers. -/

/-- **The labels a table scan needs**, with a prelude: park the rest of the encoding, restore
it, run the prelude that skips the fields before the table, read the table's length prefix,
compare each item, and return to the continuation. -/
structure TblGenSite (Λ : Type) where
  /-- Park what is left of the input. -/
  park : Λ
  /-- Restore the encoding onto the input stack. -/
  rst2 : Λ
  /-- The prelude's entry: the fields before the table. -/
  pre : Λ
  /-- The table's length prefix, first bit. -/
  tl1 : Λ
  /-- The table's length prefix, second bit. -/
  tl2 : Λ
  /-- The comparison pipeline. -/
  cmp : CmpSite Λ
  /-- Where the operation returns. -/
  cont : Λ

/-- **A machine implements a table scan**, for a table whose items are read by `ItemOk`. -/
structure TblGenOk {Λ α : Type} (M : Λ → TM2.Stmt alph Λ St) (site : TblGenSite Λ)
    (enc : α → List Bool) (cost : α → Nat) (ix tg : α → Nat) : Prop where
  /-- The rest of the encoding is parked. -/
  hpark : M site.park = shiftStmt site.park site.rst2
  /-- The encoding is restored, and the prelude begins. -/
  hrst2 : M site.rst2 = restoreStmt site.rst2 site.pre
  /-- The table's length prefix. -/
  htl1 : M site.tl1 = pairFirst site.tl2
  /-- The table's length prefix, counted. -/
  htl2 : M site.tl2 = numSecondCtr .c0 site.tl1 site.cmp.sloop
  /-- The comparison pipeline. -/
  hcmp : CmpOk M site.cmp
  /-- One table item. -/
  hitem : ItemOk M site.cmp.entry site.cmp.dupK enc cost ix tg
  /-- What the scan left unread is parked, and the operation returns. -/
  hfin : M site.cmp.fin = shiftStmt site.cmp.fin site.cont

/-- A state-table site, as a site with a trivial prelude. -/
def genOf {Λ : Type} (site : TblSite Λ) : TblGenSite Λ where
  park := site.park
  rst2 := site.rst2
  pre := site.tl1
  tl1 := site.tl1
  tl2 := site.tl2
  cmp := cmpOf site.scan
  cont := site.cont

/-! ## The conjunct -/

/-- **The conjunct this machine decides**: every rule's source is a declared state. It is the
first factor of [the checker's](../Checker/Defs.lean) `ruleOk`, and of
`Encode.Query.wellFormed`'s rules clause. -/
def rulesScoped (q : Query) : Bool :=
  q.rules.all fun r => decide ((Sum.inl r.source : Nat ⊕ Nat) ∈ q.states)

/-- The same conjunct on the tuple the machine reads. -/
def tupleScoped (t : QueryTuple) : Bool :=
  t.2.2.1.all fun r => decide ((Sum.inl r.1 : Nat ⊕ Nat) ∈ t.1)

/-- **The machine's language**: a complete query encoding every one of whose rules has a
declared source state. -/
def tabLang (bs : List Bool) : Bool :=
  match specQuery bs with
  | some (t, []) => tupleScoped t
  | _ => false

/-! ## The round traversal's fields

The grammar's own shapes at the sites reserved for a repeated check: the compiler's theorems
apply to them unchanged, so the round's traversal of the declared states, the declared letters
and a skipped rule is verified by instantiation. -/

/-- A declared state, on the round's traversal. -/
def fRState : Field QLbl (Nat ⊕ Nat) := fStateAt .rst .rsn

/-- The declared states, on the round's traversal. -/
def fRStates : Field QLbl (List (Nat ⊕ Nat)) := fListAt .rstates fRState

/-- The declared letters, on the round's traversal. -/
def fRLetters : Field QLbl (List Nat) := fListAt .rletters (fNumAt .rle)

/-- A target, on the round's traversal. -/
def fRTarget : Field QLbl TargetTuple := prodF (fNumAt .rlc) (fListAt .rpush (fNumAt .rpu))

/-- A rule's targets, on the round's traversal. -/
def fRTargets : Field QLbl (List TargetTuple) := fListAt .rtargets fRTarget

/-- **A skipped rule**, on the round's traversal: the compiled rule field, whose exit is the
subject list's loop. -/
def fRRule : Field QLbl RuleTuple := prodF (fNumAt .rrs) (prodF (fNumAt .rrp) fRTargets)

/-! ## The machine -/

/-- **The program**: the grammar's decoder, a completeness check at the finish, and the round
loop. Only the finish and the reserved `val` labels differ from `queryProgram`, so the whole
verified decoder — including the traversal a round re-runs — is inherited. -/
def tabProgram : QLbl → TM2.Stmt alph QLbl St
  -- the syntax pass ends with the complete-input policy, then the first round is set up
  | .done => inputDoneStmt (.val .rstA)
  -- locating the item this round checks
  | .val .dsp => loopCtr .skip (.num .rrs .p1) (.val .kn1)
  | .val .kn1 => pairFirst (.val .kn2)
  | .val .kn2 => numSecondCtr .key (.val .kn1) (.val .clr0)
  | .val .clr0 => clearStmt .c0 (.val .clr0) (.val .park)
  -- the table scan
  | .val .park => shiftStmt (.val .park) (.val .rst2)
  | .val .rst2 => restoreStmt (.val .rst2) (.val .tl1)
  | .val .tl1 => pairFirst (.val .tl2)
  | .val .tl2 => numSecondCtr .c0 (.val .tl1) (.val .tloop)
  | .val .tloop => loopCtr .c0 (.val .ti1) (.val .tfin)
  | .val .ti1 => pairFirst (.val .ti2)
  | .val .ti2 => tagSecondTally .itemTag (.val .tn1) (.val .tn1)
  | .val .tn1 => pairFirst (.val .tn2)
  | .val .tn2 => numSecondCtr .item (.val .tn1) (.val .tdupK)
  | .val .tdupK => dupStmt .key .aux .bak (.val .tdupK) (.val .tdupKT)
  | .val .tdupKT => dupStmt .keyTag .auxTag .bakTag (.val .tdupKT) (.val .trstK)
  | .val .trstK => copyStmt .bak .key (.val .trstK) (.val .trstKT)
  | .val .trstKT => copyStmt .bakTag .keyTag (.val .trstKT) (.val .teqI)
  | .val .teqI => eqStmt .item .aux (.val .teqI) (.val .teqT) (.val .tclrI)
  | .val .teqT => eqStmt .itemTag .auxTag (.val .teqT) (.val .tsetF) (.val .tclrI)
  | .val .tsetF => setFlagStmt (.val .tclrI)
  | .val .tclrI => clearStmt .item (.val .tclrI) (.val .tclrA)
  | .val .tclrA => clearStmt .aux (.val .tclrA) (.val .tclrIT)
  | .val .tclrIT => clearStmt .itemTag (.val .tclrIT) (.val .tclrAT)
  | .val .tclrAT => clearStmt .auxTag (.val .tclrAT) (.val .tloop)
  | .val .tfin => shiftStmt (.val .tfin) (.val .rvd)
  -- the round's verdict, and the next round
  | .val .rvd => flagContStmt (.val .clrF)
  | .val .clrF => clearStmt .flag (.val .clrF) (.val .clrK)
  | .val .clrK => clearStmt .key (.val .clrK) (.val .inc)
  | .val .inc => pushStmt .idx (.val .rstA)
  | .val .rstA => restoreStmt (.val .rstA) (.val .dupI)
  | .val .dupI => dupStmt .idx .skip .bk3 (.val .dupI) (.val .cpI)
  | .val .cpI => copyStmt .bk3 .idx (.val .cpI) (.lst .rstates .l1)
  -- every rule has been checked
  | .val .exh => shiftStmt (.val .exh) (.val .acc)
  | .val .acc => acceptStmt
  | l => queryProgram l

/-- **The machine**, bundled. Its input alphabet is `Bool`, so `Turing.initList` starts it
directly. -/
def tabReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := QLbl
  main := .lst ListSite.states LPos.l1
  σ := St
  initialState := .start
  m := tabProgram

/-- This machine's comparison pipeline. -/
def tabScan : ScanSite QLbl where
  sloop := .val .tloop
  it1 := .val .ti1
  it2 := .val .ti2
  in1 := .val .tn1
  in2 := .val .tn2
  dupK := .val .tdupK
  dupKT := .val .tdupKT
  rstK := .val .trstK
  rstKT := .val .trstKT
  eqI := .val .teqI
  eqT := .val .teqT
  setF := .val .tsetF
  clrI := .val .tclrI
  clrA := .val .tclrA
  clrIT := .val .tclrIT
  clrAT := .val .tclrAT
  fin := .val .tfin

/-- This machine's instance of the table-scan operation: the scan returns to the round's
verdict. -/
def tabSite : TblSite QLbl where
  park := .val .park
  rst2 := .val .rst2
  tl1 := .val .tl1
  tl2 := .val .tl2
  scan := tabScan
  cont := .val .rvd

/-! ## The counters a round keeps

The scan's own counters are [`Work.wst`](../Work/Defs.lean) over an arbitrary base; a round's
base is this one — the round index, the countdown of items still to skip, and the scratch the
index is duplicated through. So every stage of a round, scan included, moves between states of
the shape `Work.wst (rsts ix sk bk) …`, and nothing a scan does disturbs the traversal. -/

/-- **A round's own counters**, with an inner list's remaining count: a traversal that
dispatches **inside** an item — a rule's targets — needs both counts at once. -/
def rstsI (ix sk bk n1 : Nat) : Ctr → List Unit
  | .idx => List.replicate ix ()
  | .skip => List.replicate sk ()
  | .bk3 => List.replicate bk ()
  | .c1 => List.replicate n1 ()
  | _ => []

/-- **A round's own counters**: the round index, the skip countdown, and the scratch. -/
def rsts (ix sk bk : Nat) : Ctr → List Unit := rstsI ix sk bk 0

/-- **A round's counter state with an inner count**: both lists' remaining counts, the round's
own counters, and the **tagged** key. -/
def locTI (ix sk bk n1 rem key tag : Nat) : Ctr → List Unit :=
  wst (rstsI ix sk bk n1) key tag 0 0 0 0 0 0 0 rem

/-- The same with an untagged key. -/
def locI (ix sk bk n1 rem key : Nat) : Ctr → List Unit := locTI ix sk bk n1 rem key 0

/-- **A round's counter state**: its own counters, the subject list's remaining count on `c0`,
and the key — index and tag — being read. -/
def locT (ix sk bk rem key tag : Nat) : Ctr → List Unit :=
  wst (rsts ix sk bk) key tag 0 0 0 0 0 0 0 rem

/-- The same with an untagged key, which is what the rule checks use. -/
def loc (ix sk bk rem key : Nat) : Ctr → List Unit := locT ix sk bk rem key 0

/-- **The verdict's counter state**: the round's own counters, the key with its **tag**, and
the flag the scan left. -/
def vflT (ix fl key tag : Nat) : Ctr → List Unit :=
  wst (rsts ix 0 0) key tag 0 0 0 0 0 0 fl 0

/-- The same with an untagged key. -/
def vfl (ix fl key : Nat) : Ctr → List Unit := vflT ix fl key 0

/-! ## Passes, and how they compose

A **pass** reads the whole encoding and either hands the next pass exactly the configuration it
was given — the encoding on the input stack, every counter clear — or halts in `reject`. That
is all composition needs: `Thms.Pass.seq` chains two passes into one deciding the conjunction,
so a validator is wired by naming its passes, not by re-proving a machine. -/

/-- **A pass**: from `entry`, with the encoding on the input stack and the counters clear, the
machine either reaches `exit` with the **same** configuration (when `P`) or halts in `reject`
(when not), within `B` transitions. -/
def Pass {Λ : Type} (M : Λ → TM2.Stmt alph Λ St) (bs : List Bool) (entry exit : Λ) (B : Nat)
    (P : Bool) : Prop :=
  ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ B ∧
    runSteps M j (cfg .start entry bs [] (loc 0 0 0 0 0)) = some c ∧
    (P = true → c = cfg .start exit bs [] (loc 0 0 0 0 0)) ∧
    (P = false → Halted M c ∧ accepts c = false)

/-! ## A sweep: one repeated check

A sweep is a pass built from a **table scan called from a traversal**: round `i` locates the
`i`-th item the check applies to, reads its key, scans the table, and either advances or
rejects. The traversal is the only part that differs between checks, and it enters as two
hypotheses — locating an item, and finding none left. -/

/-- The labels a sweep's verdict and bookkeeping need, beyond its table scan's. -/
structure SwSite (Λ : Type) where
  /-- The traversal's entry: a round starts here. -/
  entry : Λ
  /-- The table scan. -/
  tbl : TblGenSite Λ
  /-- The round's verdict. -/
  rvd : Λ
  /-- Clear the flag. -/
  clrF : Λ
  /-- Clear the key. -/
  clrK : Λ
  /-- Clear the key's tag. -/
  clrKT : Λ
  /-- Advance the round index. -/
  inc : Λ
  /-- Restore the encoding for the next round. -/
  rstA : Λ
  /-- Copy the index onto the skip countdown. -/
  dupI : Λ
  /-- Put the index back. -/
  cpI : Λ
  /-- Nothing left to check: park what is left of the input. -/
  exh : Λ
  /-- Clear the index. -/
  xclr : Λ
  /-- Restore the encoding for the next pass. -/
  xrst : Λ
  /-- The next pass's entry. -/
  next : Λ

/-- **A machine implements a sweep's bookkeeping**: every hypothesis is `rfl` for a program
written as the site dictates. -/
structure SwOk {Λ : Type} (M : Λ → TM2.Stmt alph Λ St) (site : SwSite Λ) : Prop where
  /-- The scan returns to the verdict. -/
  hcont : site.tbl.cont = site.rvd
  /-- The key is cleared. -/
  hclrK : M site.clrK = clearStmt .key site.clrK site.clrKT
  /-- And its tag. -/
  hclrKT : M site.clrKT = clearStmt .keyTag site.clrKT site.inc
  /-- The index is advanced. -/
  hinc : M site.inc = pushStmt .idx site.rstA
  /-- The encoding is restored. -/
  hrstA : M site.rstA = restoreStmt site.rstA site.dupI
  /-- The index is copied onto the skip countdown. -/
  hdupI : M site.dupI = dupStmt .idx .skip .bk3 site.dupI site.cpI
  /-- And put back, and the next round begins. -/
  hcpI : M site.cpI = copyStmt .bk3 .idx site.cpI site.entry
  /-- At the end of the sweep, what is left of the input is parked. -/
  hexh : M site.exh = shiftStmt site.exh site.xclr
  /-- The index is cleared. -/
  hxclr : M site.xclr = clearStmt .idx site.xclr site.xrst
  /-- The encoding is restored, and the next pass begins. -/
  hxrst : M site.xrst = restoreStmt site.xrst site.next

/-! ## The bounds -/

/-- One round: a scan per table item — the quadratic part — plus locating the item (`lb`
transitions), the table's prelude (`p`), and the bookkeeping between rounds. -/
def swRound (L lb p : Nat) : Nat := (L + 1) * (10 * L + 44) + (12 * L + 20) + lb + p

/-- One round of #7501's rules-source sweep. -/
def roundBound (L : Nat) : Nat := (L + 1) * (10 * L + 44) + (40 * L + 100)

/-- **The machine's transition bound**: cubic in the input length — one round per rule, each
re-reading the encoding and scanning the declared states. -/
def tabBound (L : Nat) : Nat := (L + 2) * roundBound L + (10 * L + 20)

end Silmaril.Computability.Pds.Table
