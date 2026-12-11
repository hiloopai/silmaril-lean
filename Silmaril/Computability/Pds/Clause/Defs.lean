module

public import Silmaril.Computability.Pds.Table.Thms

/-!
# A complete validator clause: every rule's and every edge's conditions

[The table scan](../Table/Defs.lean) decided **one** of a rule's three conditions — its source
state is declared. This module decides [the checker's](../Checker/Defs.lean) `ruleOk` **in
full**, for every rule of a complete query encoding:

```lean
Checker.ruleOk states letters r =
  decide ((Sum.inl r.source : Nat ⊕ Nat) ∈ states) &&   -- the source is a declared state
  decide (r.pop ∈ letters) &&                           -- the popped symbol is an alphabet letter
  r.targets.all fun tg =>                               -- and every target's control location
    decide ((Sum.inl tg.location : Nat ⊕ Nat) ∈ states) --   is a declared state
```

Those are exactly the conditions the definition imposes: `ruleOk` says **nothing** about a
target's *pushed* word, and neither does `Encode.Query.wellFormed` or `Checker.valid` — the
replacement symbols are unconstrained, so there is no alphabet check for them to decide. What
*is* here is one check per rule for the first two conditions and one per **target of each
rule** for the third.

## Three passes, composed

Each condition is a **sweep**: a traversal that locates the `i`-th item the condition applies
to, reads its key, and calls [the table scan](../Table/Defs.lean) — the declared states for
the first and third, the **alphabet** for the second, which is the operation's table selection
at work. A sweep hands the next pass the configuration it was given, so

```lean
Pass.seq : Pass M bs e₁ e₂ B₁ P → Pass M bs e₂ e₃ B₂ Q → Pass M bs e₁ e₃ (B₁ + B₂) (P && Q)
```

composes them, and `Pass.decides` turns the composite into a decision. The third sweep's
traversal dispatches **inside** a rule, at each target, with the same global skip countdown, so
no nested index is needed: the keys of the item a round checks are the flattened targets.

## Seven passes

Three sweeps decide `ruleOk` for every rule, three more the edges' membership conditions — the
source, the letter, and every obligation, the last also testing the key's **tag**, which is
`Checker.edgeNoRoot` — and the seventh is the **lockstep walk** that decides
`Checker.edgeOk`'s canonicality conjunct: the declared states read one at a time against one
edge's obligation list and a cursor into it. `Sweep.s7` and `Sweep.s8` are the two site copies
that pass needs; they are one pass, not two.

An eighth pass decides `Checker.valid`'s **first** conjunct, `q.edges.Nodup`: every two
distinct positions of the edges list are told apart by their sources, their letters, or which
declared states are among their obligations — faithful on the canonical lists the seventh pass
has already secured.

**This is four of `Checker.valid`'s six conjuncts, not validation** (`Thms.valid_eq` names the
two that are left): the final states' scope and the queried state's tag and scope are not
checked here, and nothing decides reachability. See
[docs/projects/computability/pds-clause.md](../../../../docs/projects/computability/pds-clause.md),
[docs/projects/computability/pds-canon.md](../../../../docs/projects/computability/pds-canon.md) and
[docs/projects/computability/pds-dedup.md](../../../../docs/projects/computability/pds-dedup.md).
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Clause

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Turing

/-! ## The clause -/

/-- **The rules clause**: every rule's source and popped symbol are declared and every
target's control location is a declared state. This is
[`Checker.ruleOk`](../Checker/Defs.lean) for every rule. -/
def rulesClause (q : Query) : Bool := q.rules.all (Checker.ruleOk q.states q.letters)

/-- **The edge clause this machine adds**: every edge's source state and letter are declared,
and every obligation is a declared state **and** an auxiliary one. The last two are
`Checker.edgeOk`'s fourth conjunct (`Checker.edgeNoRoot`) and a **consequence** of its third
(`e.targets = canon q.states e.targets`) — not that conjunct itself, which also fixes the
obligations' order and multiplicity. -/
def edgeClause (q : Query) : Bool :=
  q.edges.all fun e =>
    decide (e.source ∈ q.states) && decide (e.letter ∈ q.letters) &&
      e.targets.all fun t => decide (t ∈ q.states) && t.isRight

/-- The rules clause on the tuple the machine reads. -/
def tupleClause (t : QueryTuple) : Bool :=
  t.2.2.1.all fun r =>
    decide ((Sum.inl r.1 : Nat ⊕ Nat) ∈ t.1) && decide (r.2.1 ∈ t.2.1) &&
      r.2.2.all fun tg => decide ((Sum.inl tg.1 : Nat ⊕ Nat) ∈ t.1)

/-- The edge clause on the tuple. -/
def tupleEdges (t : QueryTuple) : Bool :=
  t.2.2.2.1.all fun e =>
    decide (e.1 ∈ t.1) && decide (e.2.1 ∈ t.2.1) &&
      e.2.2.all fun x => decide (x ∈ t.1) && x.isRight

/-! ## Deduplication, as a clause

`Checker.valid`'s first conjunct is `q.edges.Nodup`. Two edges are equal when their sources,
their letters and their **ordered** obligation lists agree, so telling them apart is a
three-part test — and with the obligation lists **canonical**, which the seventh pass decides,
a canonical list is `states.filter (· ∈ T)`, so it is determined by **which declared states
occur in it**. Membership of the declared states is therefore a faithful comparison of the
lists (`Thms.nodupClause_canon`), and the pass is a scan per declared state per pair. One bit
per scan is all it has to remember, and it remembers it in the program counter. -/

/-- **How the deduplication pass tells two edges apart**: their sources differ, their letters
differ, or some **declared** state is an obligation of one and not of the other. -/
def pairDiff (S : List (Nat ⊕ Nat)) (e e' : Saturation.Edge (Nat ⊕ Nat) Nat) : Bool :=
  !decide (e.source = e'.source) || !decide (e.letter = e'.letter) ||
    S.any fun x => decide (x ∈ e.targets) != decide (x ∈ e'.targets)

/-- **The deduplication clause**: every two distinct positions of the edges list are told
apart. On canonical obligation lists this is `q.edges.Nodup`. -/
def nodupClause (q : Query) : Bool :=
  decide (q.edges.Pairwise fun e e' => pairDiff q.states e e' = true)

/-- The same test on the tuples the machine reads. -/
def tuplePairDiff (S : List (Nat ⊕ Nat)) (e e' : EdgeTuple) : Bool :=
  !decide (e.1 = e'.1) || !decide (e.2.1 = e'.2.1) ||
    S.any fun x => decide (x ∈ e.2.2) != decide (x ∈ e'.2.2)

/-- The deduplication clause on the tuple. -/
def tupleNodup (t : QueryTuple) : Bool :=
  decide (t.2.2.2.1.Pairwise fun e e' => tuplePairDiff t.1 e e' = true)

/-- **The canonicality clause**: every edge's obligation list is the canonical one. This is
`Checker.edgeOk`'s **third** conjunct, for every edge — the one the membership sweeps only
imply. -/
def canonClause (q : Query) : Bool :=
  q.edges.all fun e => decide (e.targets = Saturation.canon q.states e.targets)

/-- The canonicality clause on the tuple the machine reads. -/
def tupleCanon (t : QueryTuple) : Bool :=
  t.2.2.2.1.all fun e => decide (e.2.2 = Saturation.canon t.1 e.2.2)

/-! ## The final states and the queried root, as clauses

`Checker.valid`'s last two conjuncts. Both are the generic sweep's shape: a key per item of a
field, scanned against the declared states — with the root's verdict also testing that the key
carries **no** tag, which is `Sum.isLeft`. -/

/-- **The final-states clause**: every final state is declared. -/
def finalClause (q : Query) : Bool := q.final.all fun x => decide (x ∈ q.states)

/-- The same clause on the tuple the machine reads. -/
def tupleFinal (t : QueryTuple) : Bool := t.2.2.2.2.1.all fun x => decide (x ∈ t.1)

/-- **The queried root's clause**: the state the query asks about is a control root and is
declared. -/
def rootClause (q : Query) : Bool := q.queryState.isLeft && decide (q.queryState ∈ q.states)

/-- The same clause on the tuple the machine reads. -/
def tupleRoot (t : QueryTuple) : Bool :=
  t.2.2.2.2.2.1.isLeft && decide (t.2.2.2.2.2.1 ∈ t.1)

/-- **The machine's language**: a complete query encoding all of whose rules satisfy
`Checker.ruleOk`, all of whose edges satisfy the edge clause, all of whose obligation lists are
canonical, whose edges are pairwise told apart, all of whose final states are declared, and
whose queried root is a declared control root. This is `Checker.valid`, exactly
(`Thms.clLang_valid`). -/
def clLang (bs : List Bool) : Bool :=
  match specQuery bs with
  | some (t, []) => tupleClause t && tupleEdges t && tupleCanon t && tupleNodup t &&
      tupleFinal t && tupleRoot t
  | _ => false

/-- **Four of `Checker.valid`'s six conjuncts**: the edges are deduplicated, every edge
satisfies `Checker.edgeOk` and every rule `Checker.ruleOk`. `Thms.valid_eq` splits `valid`
into this and its last two conjuncts — the final states' scope and the queried state's two
conditions — which the ninth and tenth sweeps decide. -/
def validEdgesRules (q : Query) : Bool :=
  decide q.edges.Nodup && q.edges.all (Checker.edgeOk q.states q.letters) &&
    q.rules.all (Checker.ruleOk q.states q.letters)

/-! ## The keys each sweep checks -/

/-- The first sweep's keys: every rule's source, as a control root. -/
def srcKeys (r : RuleTuple) : List (Nat ⊕ Nat) := [Sum.inl r.1]

/-- The second sweep's keys: every rule's popped symbol, as an untagged index — the alphabet's
items carry no tag either. -/
def popKeys (r : RuleTuple) : List (Nat ⊕ Nat) := [Sum.inl r.2.1]

/-- The third sweep's keys: the control location of **every target** of a rule. -/
def locKeys (r : RuleTuple) : List (Nat ⊕ Nat) := r.2.2.map fun tg => Sum.inl tg.1

/-- The fourth sweep's keys: an edge's source state — **tagged**, so a control root and an
auxiliary state with the same index are different keys. -/
def esrcKeys (e : EdgeTuple) : List (Nat ⊕ Nat) := [e.1]

/-- The fifth sweep's keys: an edge's letter. -/
def eletKeys (e : EdgeTuple) : List (Nat ⊕ Nat) := [Sum.inl e.2.1]

/-- The sixth sweep's keys: **every obligation** of an edge, tagged. -/
def eobKeys (e : EdgeTuple) : List (Nat ⊕ Nat) := e.2.2

/-- The ninth sweep's keys: a final state **is** its key, tagged — a final auxiliary state and
a final control root are different keys. -/
def finKeys (x : Nat ⊕ Nat) : List (Nat ⊕ Nat) := [x]

/-! ## The traversal's fields, per sweep

The grammar's own shapes at the sites each sweep reserves, so the compiler's theorems apply by
instantiation. -/

/-- A declared state, on a sweep's traversal. -/
def fState (s : Sweep) : Field QLbl (Nat ⊕ Nat) := fStateAt (.st' s .st) (.sn' s .sn)

/-- The declared states, on a sweep's traversal. -/
def fStates (s : Sweep) : Field QLbl (List (Nat ⊕ Nat)) := fListAt (.ls' s .states) (fState s)

/-- The declared letters, on a sweep's traversal. -/
def fLetters (s : Sweep) : Field QLbl (List Nat) := fListAt (.ls' s .letters) (fNumAt (.sn' s .le))

/-- A target, on a sweep's traversal. -/
def fTarget (s : Sweep) : Field QLbl TargetTuple :=
  prodF (fNumAt (.sn' s .lc)) (fListAt (.ls' s .push) (fNumAt (.sn' s .pu)))

/-- A rule's targets, on a sweep's traversal. -/
def fTargets (s : Sweep) : Field QLbl (List TargetTuple) :=
  fListAt (.ls' s .targets) (fTarget s)

/-- A rule, on a sweep's traversal: what skipping one item costs. -/
def fRule (s : Sweep) : Field QLbl RuleTuple :=
  prodF (fNumAt (.sn' s .rs)) (prodF (fNumAt (.sn' s .rp)) (fTargets s))

/-- The system's rules, on a sweep's traversal: what the edge sweeps skip wholesale. -/
def fRules (s : Sweep) : Field QLbl (List RuleTuple) := fListAt (.ls' s .rules) (fRule s)

/-- A target's push word, on a sweep's traversal. -/
def fPush (s : Sweep) : Field QLbl (List Nat) := fListAt (.ls' s .push) (fNumAt (.sn' s .pu))

/-- An edge's source state, on a sweep's traversal. -/
def fESource (s : Sweep) : Field QLbl (Nat ⊕ Nat) := fStateAt (.st' s .es) (.sn' s .en)

/-- An edge's obligation state, on a sweep's traversal. -/
def fEOb (s : Sweep) : Field QLbl (Nat ⊕ Nat) := fStateAt (.st' s .ets) (.sn' s .etn)

/-- An edge's obligation list, on a sweep's traversal. -/
def fEObs (s : Sweep) : Field QLbl (List (Nat ⊕ Nat)) := fListAt (.ls' s .etargets) (fEOb s)

/-- An edge, on a sweep's traversal: what skipping one item costs. -/
def fEdge (s : Sweep) : Field QLbl EdgeTuple :=
  prodF (fESource s) (prodF (fNumAt (.sn' s .ew)) (fEObs s))

/-- A **dispatched** declared state, read plainly when the walk skips it. -/
def fDState (s : Sweep) : Field QLbl (Nat ⊕ Nat) := fStateAt (.st' s .dst) (.sn' s .dsn)

/-- An obligation of the **checked** edge, read plainly when the cursor walk skips it. -/
def fQOb (s : Sweep) : Field QLbl (Nat ⊕ Nat) := fStateAt (.st' s .qets) (.sn' s .qetn)

/-- The checked edge's source state, read plainly. -/
def fQSource (s : Sweep) : Field QLbl (Nat ⊕ Nat) := fStateAt (.st' s .qes) (.sn' s .qen)

/-- The declared states as the **alphabet scan's prelude**. -/
def fPState (s : Sweep) : Field QLbl (Nat ⊕ Nat) := fStateAt (.st' s .pst) (.sn' s .psn)

/-- The prelude: the states field, read to reach the alphabet. -/
def fPStates (s : Sweep) : Field QLbl (List (Nat ⊕ Nat)) :=
  fListAt (.ls' s .pstates) (fPState s)

/-- The system's edges, on a sweep's traversal: what the last two sweeps skip wholesale. -/
def fEdges (s : Sweep) : Field QLbl (List EdgeTuple) := fListAt (.ls' s .edges) (fEdge s)

/-- A final state, on a sweep's traversal. -/
def fFState (s : Sweep) : Field QLbl (Nat ⊕ Nat) := fStateAt (.st' s .fs') (.sn' s .fn')

/-- The automaton's final states, on a sweep's traversal: the ninth sweep's subject list, and
the tenth's last prelude field. -/
def fFinal (s : Sweep) : Field QLbl (List (Nat ⊕ Nat)) := fListAt (.ls' s .final) (fFState s)

/-- The queried state, read plainly — which is what the tenth sweep's traversal does once it
has been checked. -/
def fQRoot (s : Sweep) : Field QLbl (Nat ⊕ Nat) := fStateAt (.st' s .qs') (.sn' s .qn')

/-! ## The machine -/

/-- **The program**: the grammar's decoder, the complete-input policy at its finish, and three
sweeps. Only the finish and the reserved `sw` labels differ from `queryProgram`, so the whole
verified decoder — including the traversals the sweeps re-run — is inherited. -/
def clProgram : QLbl → TM2.Stmt alph QLbl St
  -- the syntax pass hands the first sweep the restored encoding
  | .done => inputDoneStmt (.sw .s1 .erst)
  | .sw .s1 .erst => restoreStmt (.sw .s1 .erst) (.lst (.ls' .s1 .states) .l1)
  -- sweep one: the rule's source, read as the key
  | .sw .s1 .dsp => loopCtr .skip (.num (.sn' .s1 .rs) .p1) (.sw .s1 .kn1)
  | .sw .s1 .kn1 => pairFirst (.sw .s1 .kn2)
  | .sw .s1 .kn2 => numSecondCtr .key (.sw .s1 .kn1) (.sw .s1 .clr0)
  -- sweep two: the source read plainly, then the popped symbol as the key
  | .sw .s2 .dsp => loopCtr .skip (.num (.sn' .s2 .rs) .p1) (.sw .s2 .kn1)
  | .sw .s2 .kn1 => pairFirst (.sw .s2 .kn2)
  | .sw .s2 .kn2 => numSecond (.sw .s2 .kn1) (.sw .s2 .pn1)
  | .sw .s2 .pn1 => pairFirst (.sw .s2 .pn2)
  | .sw .s2 .pn2 => numSecondCtr .key (.sw .s2 .pn1) (.sw .s2 .clr0)
  -- sweep three: the dispatch is **inside** a rule, at each target
  | .sw .s3 .tdsp => loopCtr .skip (.num (.sn' .s3 .lc) .p1) (.sw .s3 .tkn1)
  | .sw .s3 .tkn1 => pairFirst (.sw .s3 .tkn2)
  | .sw .s3 .tkn2 => numSecondCtr .key (.sw .s3 .tkn1) (.sw .s3 .clr1)
  -- sweep four: an edge's source state, read as a **tagged** key
  | .sw .s4 .dsp => loopCtr .skip (.tag (.st' .s4 .es) .p1) (.sw .s4 .kt1)
  | .sw .s4 .kt1 => pairFirst (.sw .s4 .kt2)
  | .sw .s4 .kt2 => tagSecondTally .keyTag (.sw .s4 .kn1) (.sw .s4 .kn1)
  | .sw .s4 .kn1 => pairFirst (.sw .s4 .kn2)
  | .sw .s4 .kn2 => numSecondCtr .key (.sw .s4 .kn1) (.sw .s4 .clr0)
  -- sweep five: the source read plainly, then the edge's letter as the key
  | .sw .s5 .dsp => loopCtr .skip (.tag (.st' .s5 .es) .p1) (.sw .s5 .kt1)
  | .sw .s5 .kt1 => pairFirst (.sw .s5 .kt2)
  | .sw .s5 .kt2 => tagSecond (.sw .s5 .kn1) (.sw .s5 .kn1)
  | .sw .s5 .kn1 => pairFirst (.sw .s5 .kn2)
  | .sw .s5 .kn2 => numSecond (.sw .s5 .kn1) (.sw .s5 .pn1)
  | .sw .s5 .pn1 => pairFirst (.sw .s5 .pn2)
  | .sw .s5 .pn2 => numSecondCtr .key (.sw .s5 .pn1) (.sw .s5 .clr0)
  -- sweep six: the dispatch is **inside** an edge, at each obligation, read tagged
  | .sw .s6 .tdsp => loopCtr .skip (.tag (.st' .s6 .ets) .p1) (.sw .s6 .tkt1)
  | .sw .s6 .tkt1 => pairFirst (.sw .s6 .tkt2)
  | .sw .s6 .tkt2 => tagSecondTally .keyTag (.sw .s6 .tkn1) (.sw .s6 .tkn1)
  | .sw .s6 .tkn1 => pairFirst (.sw .s6 .tkn2)
  | .sw .s6 .tkn2 => numSecondCtr .key (.sw .s6 .tkn1) (.sw .s6 .clr1)
  -- sweep seven: the declared states, dispatched one at a time, as the lockstep walk's subject
  | .sw .s7 .sdsp => loopCtr .skip (.tag (.st' .s7 .dst) .p1) (.sw .s7 .kt1)
  | .sw .s7 .kt1 => pairFirst (.sw .s7 .kt2)
  | .sw .s7 .kt2 => tagSecondTally .keyTag (.sw .s7 .kn1) (.sw .s7 .kn1)
  | .sw .s7 .kn1 => pairFirst (.sw .s7 .kn2)
  | .sw .s7 .kn2 => numSecondCtr .key (.sw .s7 .kn1) (.sw .s7 .clr0)
  -- the membership scan's prelude: the edge index onto the skip countdown, then the fields
  | .sw .s7 .cdup => dupStmt .idx .skip .bk3 (.sw .s7 .cdup) (.sw .s7 .ccp)
  | .sw .s7 .ccp => copyStmt .bk3 .idx (.sw .s7 .ccp) (.lst (.ls' .s7 .states) .l1)
  | .sw .s7 .edsp => loopCtr .skip (.tag (.st' .s7 .es) .p1) (.tag (.st' .s7 .qes) .p1)
  | .sw .s7 .qc0 => clearStmt .c0 (.sw .s7 .qc0) (.sw .s7 .tl1)
  | .sw .s7 .rst2 => restoreStmt (.sw .s7 .rst2) (.sw .s7 .cdup)
  -- the membership verdict: a hit becomes one tick, a miss advances the state index
  | .sw .s7 .rvd => loopCtr .flag (.sw .s7 .hit) (.sw .s7 .miss)
  | .sw .s7 .hit => clearStmt .flag (.sw .s7 .hit) (.sw .s7 .hit2)
  | .sw .s7 .hit2 => pushStmt .flag (.sw .s7 .crst)
  | .sw .s7 .miss => clearStmt .flag (.sw .s7 .miss) (.sw .s7 .clrK)
  -- the declared states are exhausted: the cursor is checked by the same compare traversal
  | .sw .s7 .efin => shiftStmt (.sw .s7 .efin) (.sw .s7 .crst)
  | .sw .s7 .crst => restoreStmt (.sw .s7 .crst) (.sw .s8 .cdup)
  -- the next state index
  | .sw .s7 .clrKT => clearStmt .keyTag (.sw .s7 .clrKT) (.sw .s7 .jup)
  | .sw .s7 .jup => pushStmt .ix2 (.sw .s7 .rstA)
  | .sw .s7 .rstA => restoreStmt (.sw .s7 .rstA) (.sw .s7 .dupI)
  | .sw .s7 .dupI => dupStmt .ix2 .skip .bk3 (.sw .s7 .dupI) (.sw .s7 .cpI)
  | .sw .s7 .cpI => copyStmt .bk3 .ix2 (.sw .s7 .cpI) (.lst (.ls' .s7 .dstates) .l1)
  -- the handover: every counter this pass keeps is dropped
  | .sw .s7 .exh => shiftStmt (.sw .s7 .exh) (.sw .s7 .xclrK)
  | .sw .s8 .exh => shiftStmt (.sw .s8 .exh) (.sw .s7 .xclrK)
  | .sw .s7 .xclrK => clearStmt .key (.sw .s7 .xclrK) (.sw .s7 .xclrT)
  | .sw .s7 .xclrT => clearStmt .keyTag (.sw .s7 .xclrT) (.sw .s7 .xclr)
  | .sw .s7 .xclr => clearStmt .idx (.sw .s7 .xclr) (.sw .s7 .xclr2)
  | .sw .s7 .xclr2 => clearStmt .ix2 (.sw .s7 .xclr2) (.sw .s7 .xclr3)
  | .sw .s7 .xclr3 => clearStmt .cur (.sw .s7 .xclr3) (.sw .s7 .xrst)
  | .sw .s7 .xrst => restoreStmt (.sw .s7 .xrst) (.sw .s13 .kini)
  -- sweep eight: the compare traversal, which reads the obligation at the cursor
  | .sw .s8 .cdup => dupStmt .idx .skip .bk3 (.sw .s8 .cdup) (.sw .s8 .ccp)
  | .sw .s8 .ccp => copyStmt .bk3 .idx (.sw .s8 .ccp) (.lst (.ls' .s8 .states) .l1)
  | .sw .s8 .edsp => loopCtr .skip (.tag (.st' .s8 .es) .p1) (.tag (.st' .s8 .qes) .p1)
  | .sw .s8 .qc0 => dupStmt .cur .skip .bk3 (.sw .s8 .qc0) (.sw .s8 .cpM)
  | .sw .s8 .cpM => copyStmt .bk3 .cur (.sw .s8 .cpM) (.lst (.ls' .s8 .qetargets) .l1)
  | .sw .s8 .tdsp => loopCtr .skip (.tag (.st' .s8 .qets) .p1) (.sw .s8 .qtee)
  -- the obligation at the cursor: a hit compares it against the key, the end round rejects
  | .sw .s8 .qtee => loopCtr .flag (.sw .s8 .clr1) (.sw .s8 .qrej)
  | .sw .s8 .clr0 => clearStmt .c0 (.sw .s8 .clr0) (.sw .s8 .qcz)
  | .sw .s8 .qcz => pushStmt .c0 (.sw .s8 .tloop)
  | .sw .s8 .clrKT => clearStmt .keyTag (.sw .s8 .clrKT) (.sw .s8 .mup)
  | .sw .s8 .mup => pushStmt .cur (.sw .s7 .jup)
  -- the obligations are exhausted: in a hit round the cursor overran, otherwise it must be even
  | .sw .s8 .qex => loopCtr .flag (.sw .s8 .qrej) (.sw .s8 .qend)
  | .sw .s8 .qend => emptyContOn .skip (.sw .s8 .eok)
  | .sw .s8 .eok => loopCtr .c0 (.sw .s8 .more) (.sw .s8 .qdone)
  | .sw .s8 .more => clearStmt .c0 (.sw .s8 .more) (.sw .s8 .mclr)
  | .sw .s8 .mclr => clearStmt .cur (.sw .s8 .mclr) (.sw .s8 .jclr)
  | .sw .s8 .jclr => clearStmt .ix2 (.sw .s8 .jclr) (.sw .s8 .iup)
  | .sw .s8 .iup => pushStmt .idx (.sw .s8 .apark)
  | .sw .s8 .apark => shiftStmt (.sw .s8 .apark) (.sw .s7 .rstA)
  | .sw .s8 .qdone => shiftStmt (.sw .s8 .qdone) (.sw .s7 .xclrK)
  -- the deduplication pass: pairs of edges, told apart by source, letter or obligations
  -- its entry: the second edge index starts one past the first
  | .sw .s13 .kini => pushStmt .ix2 (.sw .s13 .cdup)
  -- the first edge's source, tallied as the key
  | .sw .s13 .cdup => dupStmt .idx .skip .bk3 (.sw .s13 .cdup) (.sw .s13 .ccp)
  | .sw .s13 .ccp => copyStmt .bk3 .idx (.sw .s13 .ccp) (.lst (.ls' .s13 .states) .l1)
  | .sw .s13 .edsp => loopCtr .skip (.tag (.st' .s13 .es) .p1) (.sw .s13 .kt1)
  | .sw .s13 .kt1 => pairFirst (.sw .s13 .kt2)
  | .sw .s13 .kt2 => tagSecondTally .keyTag (.sw .s13 .kn1) (.sw .s13 .kn1)
  | .sw .s13 .kn1 => pairFirst (.sw .s13 .kn2)
  | .sw .s13 .kn2 => numSecondCtr .key (.sw .s13 .kn1) (.sw .s13 .clr0)
  | .sw .s13 .rst2 => restoreStmt (.sw .s13 .rst2) (.sw .s14 .cdup)
  -- every pair has been checked: the first edge index ran past the edges
  | .sw .s13 .exh => shiftStmt (.sw .s13 .exh) (.sw .s13 .hpark)
  | .sw .s13 .hpark => clearStmt .skip (.sw .s13 .hpark) (.sw .s13 .hclrJ)
  | .sw .s13 .hclrJ => clearStmt .cur (.sw .s13 .hclrJ) (.sw .s13 .hclrX)
  | .sw .s13 .hclrX => clearStmt .ix2 (.sw .s13 .hclrX) (.sw .s13 .hclrI)
  | .sw .s13 .hclrI => clearStmt .idx (.sw .s13 .hclrI) (.sw .s13 .hrst)
  | .sw .s13 .hrst => restoreStmt (.sw .s13 .hrst) (.lst (.ls' .s17 .states) .l1)
  -- the second edge's source, compared against it as a one-item table
  | .sw .s14 .cdup => dupStmt .ix2 .skip .bk3 (.sw .s14 .cdup) (.sw .s14 .ccp)
  | .sw .s14 .ccp => copyStmt .bk3 .ix2 (.sw .s14 .ccp) (.lst (.ls' .s14 .states) .l1)
  | .sw .s14 .edsp => loopCtr .skip (.tag (.st' .s14 .es) .p1) (.sw .s14 .qc0)
  | .sw .s14 .qc0 => clearStmt .c0 (.sw .s14 .qc0) (.sw .s14 .qcz)
  | .sw .s14 .qcz => pushStmt .c0 (.sw .s14 .tloop)
  | .sw .s14 .rvd => loopCtr .flag (.sw .s14 .agr) (.sw .s14 .dif)
  | .sw .s14 .agr => clearStmt .flag (.sw .s14 .agr) (.sw .s14 .clrK)
  | .sw .s14 .clrKT => clearStmt .keyTag (.sw .s14 .clrKT) (.sw .s14 .rstA)
  | .sw .s14 .rstA => restoreStmt (.sw .s14 .rstA) (.sw .s15 .cdup)
  | .sw .s14 .dif => clearStmt .flag (.sw .s14 .dif) (.sw .s16 .padv)
  | .sw .s14 .exh => shiftStmt (.sw .s14 .exh) (.sw .s16 .nxi)
  -- the first edge's letter, tallied as the key
  | .sw .s15 .cdup => dupStmt .idx .skip .bk3 (.sw .s15 .cdup) (.sw .s15 .ccp)
  | .sw .s15 .ccp => copyStmt .bk3 .idx (.sw .s15 .ccp) (.lst (.ls' .s15 .states) .l1)
  | .sw .s15 .edsp => loopCtr .skip (.tag (.st' .s15 .es) .p1) (.tag (.st' .s15 .qes) .p1)
  | .sw .s15 .pn1 => pairFirst (.sw .s15 .pn2)
  | .sw .s15 .pn2 => numSecondCtr .key (.sw .s15 .pn1) (.sw .s15 .clr0)
  | .sw .s15 .rst2 => restoreStmt (.sw .s15 .rst2) (.sw .s16 .cdup)
  | .sw .s15 .exh => shiftStmt (.sw .s15 .exh) (.sw .s16 .nxi)
  -- the second edge's letter, compared against it as a one-item table of numbers
  | .sw .s16 .cdup => dupStmt .ix2 .skip .bk3 (.sw .s16 .cdup) (.sw .s16 .ccp)
  | .sw .s16 .ccp => copyStmt .bk3 .ix2 (.sw .s16 .ccp) (.lst (.ls' .s16 .states) .l1)
  | .sw .s16 .edsp => loopCtr .skip (.tag (.st' .s16 .es) .p1) (.tag (.st' .s16 .qes) .p1)
  | .sw .s16 .qc0 => clearStmt .c0 (.sw .s16 .qc0) (.sw .s16 .qcz)
  | .sw .s16 .qcz => pushStmt .c0 (.sw .s16 .tloop)
  | .sw .s16 .tloop => loopCtr .c0 (.sw .s16 .tn1) (.sw .s16 .tfin)
  | .sw .s16 .rvd => loopCtr .flag (.sw .s16 .agr) (.sw .s16 .dif)
  | .sw .s16 .agr => clearStmt .flag (.sw .s16 .agr) (.sw .s16 .clrK)
  | .sw .s16 .clrKT => clearStmt .keyTag (.sw .s16 .clrKT) (.sw .s9 .rstA)
  | .sw .s16 .dif => clearStmt .flag (.sw .s16 .dif) (.sw .s16 .padv)
  | .sw .s16 .exh => shiftStmt (.sw .s16 .exh) (.sw .s16 .nxi)
  -- the pair is done: the second edge index advances
  | .sw .s16 .padv => clearStmt .key (.sw .s16 .padv) (.sw .s16 .pclrT)
  | .sw .s16 .pclrT => clearStmt .keyTag (.sw .s16 .pclrT) (.sw .s16 .pclrJ)
  | .sw .s16 .pclrJ => clearStmt .cur (.sw .s16 .pclrJ) (.sw .s16 .pup)
  | .sw .s16 .pup => pushStmt .ix2 (.sw .s16 .prst)
  | .sw .s16 .prst => restoreStmt (.sw .s16 .prst) (.sw .s13 .cdup)
  -- the second edge index ran past the edges: the first one advances
  | .sw .s16 .nxi => clearStmt .key (.sw .s16 .nxi) (.sw .s16 .nclrT)
  | .sw .s16 .nclrT => clearStmt .keyTag (.sw .s16 .nclrT) (.sw .s16 .nclrJ)
  | .sw .s16 .nclrJ => clearStmt .cur (.sw .s16 .nclrJ) (.sw .s16 .nclrF)
  | .sw .s16 .nclrF => clearStmt .flag (.sw .s16 .nclrF) (.sw .s16 .nclrS)
  | .sw .s16 .nclrS => clearStmt .skip (.sw .s16 .nclrS) (.sw .s16 .nclrX)
  | .sw .s16 .nclrX => clearStmt .ix2 (.sw .s16 .nclrX) (.sw .s16 .niup)
  | .sw .s16 .niup => pushStmt .idx (.sw .s16 .ndup)
  | .sw .s16 .ndup => dupStmt .idx .ix2 .bk3 (.sw .s16 .ndup) (.sw .s16 .ncp)
  | .sw .s16 .ncp => copyStmt .bk3 .idx (.sw .s16 .ncp) (.sw .s16 .nkup)
  | .sw .s16 .nkup => pushStmt .ix2 (.sw .s16 .nrst)
  | .sw .s16 .nrst => restoreStmt (.sw .s16 .nrst) (.sw .s13 .cdup)
  -- the declared state a pair's obligation test is at
  | .sw .s9 .sdsp => loopCtr .skip (.tag (.st' .s9 .dst) .p1) (.sw .s9 .kt1)
  | .sw .s9 .kt1 => pairFirst (.sw .s9 .kt2)
  | .sw .s9 .kt2 => tagSecondTally .keyTag (.sw .s9 .kn1) (.sw .s9 .kn1)
  | .sw .s9 .kn1 => pairFirst (.sw .s9 .kn2)
  | .sw .s9 .kn2 => numSecondCtr .key (.sw .s9 .kn1) (.sw .s9 .clr0)
  | .sw .s9 .clr0 => clearStmt .c0 (.sw .s9 .clr0) (.sw .s10 .park)
  -- the declared states are exhausted and every test found them alike: a duplicate
  | .sw .s9 .efin => TM2.Stmt.halt
  -- the next declared state
  | .sw .s9 .jup => pushStmt .cur (.sw .s9 .rstA)
  | .sw .s9 .rstA => restoreStmt (.sw .s9 .rstA) (.sw .s9 .dupI)
  | .sw .s9 .dupI => dupStmt .cur .skip .bk3 (.sw .s9 .dupI) (.sw .s9 .cpI)
  | .sw .s9 .cpI => copyStmt .bk3 .cur (.sw .s9 .cpI) (.lst (.ls' .s9 .dstates) .l1)
  -- the first edge's obligations, scanned for that state
  | .sw .s10 .rst2 => restoreStmt (.sw .s10 .rst2) (.sw .s10 .cdup)
  | .sw .s10 .cdup => dupStmt .idx .skip .bk3 (.sw .s10 .cdup) (.sw .s10 .ccp)
  | .sw .s10 .ccp => copyStmt .bk3 .idx (.sw .s10 .ccp) (.lst (.ls' .s10 .states) .l1)
  | .sw .s10 .edsp => loopCtr .skip (.tag (.st' .s10 .es) .p1) (.tag (.st' .s10 .qes) .p1)
  | .sw .s10 .qc0 => clearStmt .c0 (.sw .s10 .qc0) (.sw .s10 .tl1)
  | .sw .s10 .rvd => loopCtr .flag (.sw .s10 .agr) (.sw .s10 .dif)
  | .sw .s10 .agr => clearStmt .flag (.sw .s10 .agr) (.sw .s11 .park)
  | .sw .s10 .dif => clearStmt .flag (.sw .s10 .dif) (.sw .s12 .park)
  -- the second edge's obligations, when the first edge has that state
  | .sw .s11 .rst2 => restoreStmt (.sw .s11 .rst2) (.sw .s11 .cdup)
  | .sw .s11 .cdup => dupStmt .ix2 .skip .bk3 (.sw .s11 .cdup) (.sw .s11 .ccp)
  | .sw .s11 .ccp => copyStmt .bk3 .ix2 (.sw .s11 .ccp) (.lst (.ls' .s11 .states) .l1)
  | .sw .s11 .edsp => loopCtr .skip (.tag (.st' .s11 .es) .p1) (.tag (.st' .s11 .qes) .p1)
  | .sw .s11 .qc0 => clearStmt .c0 (.sw .s11 .qc0) (.sw .s11 .tl1)
  | .sw .s11 .rvd => loopCtr .flag (.sw .s11 .agr) (.sw .s11 .dif)
  | .sw .s11 .agr => clearStmt .flag (.sw .s11 .agr) (.sw .s11 .clrK)
  | .sw .s11 .clrKT => clearStmt .keyTag (.sw .s11 .clrKT) (.sw .s9 .jup)
  | .sw .s11 .dif => clearStmt .flag (.sw .s11 .dif) (.sw .s16 .padv)
  | .sw .s11 .exh => shiftStmt (.sw .s11 .exh) (.sw .s16 .nxi)
  -- and when it does not
  | .sw .s12 .rst2 => restoreStmt (.sw .s12 .rst2) (.sw .s12 .cdup)
  | .sw .s12 .cdup => dupStmt .ix2 .skip .bk3 (.sw .s12 .cdup) (.sw .s12 .ccp)
  | .sw .s12 .ccp => copyStmt .bk3 .ix2 (.sw .s12 .ccp) (.lst (.ls' .s12 .states) .l1)
  | .sw .s12 .edsp => loopCtr .skip (.tag (.st' .s12 .es) .p1) (.tag (.st' .s12 .qes) .p1)
  | .sw .s12 .qc0 => clearStmt .c0 (.sw .s12 .qc0) (.sw .s12 .tl1)
  | .sw .s12 .rvd => loopCtr .flag (.sw .s12 .dif) (.sw .s12 .agr)
  | .sw .s12 .agr => clearStmt .key (.sw .s12 .agr) (.sw .s12 .clrKT)
  | .sw .s12 .clrKT => clearStmt .keyTag (.sw .s12 .clrKT) (.sw .s9 .jup)
  | .sw .s12 .dif => clearStmt .flag (.sw .s12 .dif) (.sw .s16 .padv)
  | .sw .s12 .exh => shiftStmt (.sw .s12 .exh) (.sw .s16 .nxi)
  -- sweep nine: every final state, read as a **tagged** key
  | .sw .s17 .dsp => loopCtr .skip (.tag (.st' .s17 .fs') .p1) (.sw .s17 .kt1)
  | .sw .s17 .kt1 => pairFirst (.sw .s17 .kt2)
  | .sw .s17 .kt2 => tagSecondTally .keyTag (.sw .s17 .kn1) (.sw .s17 .kn1)
  | .sw .s17 .kn1 => pairFirst (.sw .s17 .kn2)
  | .sw .s17 .kn2 => numSecondCtr .key (.sw .s17 .kn1) (.sw .s17 .clr0)
  | .sw .s17 .xrst => restoreStmt (.sw .s17 .xrst) (.lst (.ls' .s18 .states) .l1)
  -- sweep ten: the queried root, read as a tagged key — and its verdict tests that the tag is
  -- **empty**, which is `Sum.isLeft`
  | .sw .s18 .dsp => loopCtr .skip (.tag (.st' .s18 .qs') .p1) (.sw .s18 .kt1)
  | .sw .s18 .kt1 => pairFirst (.sw .s18 .kt2)
  | .sw .s18 .kt2 => tagSecondTally .keyTag (.sw .s18 .kn1) (.sw .s18 .kn1)
  | .sw .s18 .kn1 => pairFirst (.sw .s18 .kn2)
  | .sw .s18 .kn2 => numSecondCtr .key (.sw .s18 .kn1) (.sw .s18 .clr0)
  | .sw .s18 .rvd => flagContStmt (.sw .s18 .rvdT)
  | .sw .s18 .rvdT => emptyContOn .keyTag (.sw .s18 .clrF)
  -- every conjunct is decided: accept, with the encoding intact
  | .sw .s18 .xrst => restoreStmt (.sw .s18 .xrst) (.sw .s18 .acc)
  | .sw .s18 .acc => acceptStmt
  | .sw s .clr1 => clearStmt .c1 (.sw s .clr1) (.sw s .clr0)
  -- every sweep: drop the counts, scan the table, decide, advance
  | .sw s .clr0 => clearStmt .c0 (.sw s .clr0) (.sw s .park)
  | .sw s .park => shiftStmt (.sw s .park) (.sw s .rst2)
  | .sw .s2 .rst2 => restoreStmt (.sw .s2 .rst2) (.lst (.ls' .s2 .pstates) .l1)
  | .sw .s5 .rst2 => restoreStmt (.sw .s5 .rst2) (.lst (.ls' .s5 .pstates) .l1)
  | .sw s .rst2 => restoreStmt (.sw s .rst2) (.sw s .tl1)
  | .sw s .tl1 => pairFirst (.sw s .tl2)
  | .sw s .tl2 => numSecondCtr .c0 (.sw s .tl1) (.sw s .tloop)
  | .sw .s2 .tloop => loopCtr .c0 (.sw .s2 .tn1) (.sw .s2 .tfin)
  | .sw .s5 .tloop => loopCtr .c0 (.sw .s5 .tn1) (.sw .s5 .tfin)
  | .sw s .tloop => loopCtr .c0 (.sw s .ti1) (.sw s .tfin)
  | .sw s .ti1 => pairFirst (.sw s .ti2)
  | .sw s .ti2 => tagSecondTally .itemTag (.sw s .tn1) (.sw s .tn1)
  | .sw s .tn1 => pairFirst (.sw s .tn2)
  | .sw s .tn2 => numSecondCtr .item (.sw s .tn1) (.sw s .tdupK)
  | .sw s .tdupK => dupStmt .key .aux .bak (.sw s .tdupK) (.sw s .tdupKT)
  | .sw s .tdupKT => dupStmt .keyTag .auxTag .bakTag (.sw s .tdupKT) (.sw s .trstK)
  | .sw s .trstK => copyStmt .bak .key (.sw s .trstK) (.sw s .trstKT)
  | .sw s .trstKT => copyStmt .bakTag .keyTag (.sw s .trstKT) (.sw s .teqI)
  | .sw s .teqI => eqStmt .item .aux (.sw s .teqI) (.sw s .teqT) (.sw s .tclrI)
  | .sw s .teqT => eqStmt .itemTag .auxTag (.sw s .teqT) (.sw s .tsetF) (.sw s .tclrI)
  | .sw s .tsetF => setFlagStmt (.sw s .tclrI)
  | .sw s .tclrI => clearStmt .item (.sw s .tclrI) (.sw s .tclrA)
  | .sw s .tclrA => clearStmt .aux (.sw s .tclrA) (.sw s .tclrIT)
  | .sw s .tclrIT => clearStmt .itemTag (.sw s .tclrIT) (.sw s .tclrAT)
  | .sw s .tclrAT => clearStmt .auxTag (.sw s .tclrAT) (.sw s .tloop)
  | .sw s .tfin => shiftStmt (.sw s .tfin) (.sw s .rvd)
  -- the sixth sweep's verdict also tests the key's tag: an obligation must be auxiliary
  | .sw .s6 .rvd => flagContStmt (.sw .s6 .rvdT)
  | .sw .s6 .rvdT => flagContOn .keyTag (.sw .s6 .clrF)
  | .sw s .rvd => flagContStmt (.sw s .clrF)
  | .sw s .clrF => clearStmt .flag (.sw s .clrF) (.sw s .clrK)
  | .sw s .clrK => clearStmt .key (.sw s .clrK) (.sw s .clrKT)
  | .sw s .clrKT => clearStmt .keyTag (.sw s .clrKT) (.sw s .inc)
  | .sw s .inc => pushStmt .idx (.sw s .rstA)
  | .sw s .rstA => restoreStmt (.sw s .rstA) (.sw s .dupI)
  | .sw s .dupI => dupStmt .idx .skip .bk3 (.sw s .dupI) (.sw s .cpI)
  | .sw s .cpI => copyStmt .bk3 .idx (.sw s .cpI) (.lst (.ls' s .states) .l1)
  -- and the handover to the next sweep
  | .sw s .exh => shiftStmt (.sw s .exh) (.sw s .xclr)
  | .sw s .xclr => clearStmt .idx (.sw s .xclr) (.sw s .xrst)
  | .sw .s1 .xrst => restoreStmt (.sw .s1 .xrst) (.lst (.ls' .s2 .states) .l1)
  | .sw .s2 .xrst => restoreStmt (.sw .s2 .xrst) (.lst (.ls' .s3 .states) .l1)
  | .sw .s3 .xrst => restoreStmt (.sw .s3 .xrst) (.lst (.ls' .s4 .states) .l1)
  | .sw .s4 .xrst => restoreStmt (.sw .s4 .xrst) (.lst (.ls' .s5 .states) .l1)
  | .sw .s5 .xrst => restoreStmt (.sw .s5 .xrst) (.lst (.ls' .s6 .states) .l1)
  | .sw .s6 .xrst => restoreStmt (.sw .s6 .xrst) (.lst (.ls' .s7 .dstates) .l1)

  | .sw _ _ => TM2.Stmt.halt
  | l => queryProgram l

/-- **The machine**, bundled. Its input alphabet is `Bool`, so `Turing.initList` starts it
directly. -/
def clReader : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := alph
  Λ := QLbl
  main := .lst ListSite.states LPos.l1
  σ := St
  initialState := .start
  m := clProgram

/-! ## The sites, per sweep -/

/-- The comparison pipeline of a sweep whose table holds serialized states. -/
def cmpState (s : Sweep) : CmpSite QLbl where
  sloop := .sw s .tloop
  entry := .sw s .ti1
  dupK := .sw s .tdupK
  dupKT := .sw s .tdupKT
  rstK := .sw s .trstK
  rstKT := .sw s .trstKT
  eqI := .sw s .teqI
  eqT := .sw s .teqT
  setF := .sw s .tsetF
  clrI := .sw s .tclrI
  clrA := .sw s .tclrA
  clrIT := .sw s .tclrIT
  clrAT := .sw s .tclrAT
  fin := .sw s .tfin

/-- The comparison pipeline of a sweep whose table holds bare unary numbers. -/
def cmpNum (s : Sweep) : CmpSite QLbl where
  sloop := .sw s .tloop
  entry := .sw s .tn1
  dupK := .sw s .tdupK
  dupKT := .sw s .tdupKT
  rstK := .sw s .trstK
  rstKT := .sw s .trstKT
  eqI := .sw s .teqI
  eqT := .sw s .teqT
  setF := .sw s .tsetF
  clrI := .sw s .tclrI
  clrA := .sw s .tclrA
  clrIT := .sw s .tclrIT
  clrAT := .sw s .tclrAT
  fin := .sw s .tfin

/-- A sweep's table scan of the **declared states** — the encoding's first field, so no
prelude. -/
def tblStates (s : Sweep) : TblGenSite QLbl where
  park := .sw s .park
  rst2 := .sw s .rst2
  pre := .sw s .tl1
  tl1 := .sw s .tl1
  tl2 := .sw s .tl2
  cmp := cmpState s
  cont := .sw s .rvd

/-- A table scan of the **alphabet** — the encoding's second field, so the prelude reads the
states field first. -/
def tblLettersAt (s : Sweep) : TblGenSite QLbl where
  park := .sw s .park
  rst2 := .sw s .rst2
  pre := .lst (.ls' s .pstates) .l1
  tl1 := .sw s .tl1
  tl2 := .sw s .tl2
  cmp := cmpNum s
  cont := .sw s .rvd

/-- The second sweep's alphabet scan. -/
def tblLetters : TblGenSite QLbl := tblLettersAt .s2

/-- The fifth sweep's alphabet scan. -/
def tblLetters5 : TblGenSite QLbl := tblLettersAt .s5

/-- A sweep's verdict and bookkeeping. -/
def swSite (s : Sweep) (tbl : TblGenSite QLbl) (nxt : QLbl) : SwSite QLbl where
  entry := .lst (.ls' s .states) .l1
  tbl := tbl
  rvd := .sw s .rvd
  clrF := .sw s .clrF
  clrK := .sw s .clrK
  clrKT := .sw s .clrKT
  inc := .sw s .inc
  rstA := .sw s .rstA
  dupI := .sw s .dupI
  cpI := .sw s .cpI
  exh := .sw s .exh
  xclr := .sw s .xclr
  xrst := .sw s .xrst
  next := nxt

/-- The first sweep: the rules' sources against the declared states. -/
def sw1 : SwSite QLbl := swSite .s1 (tblStates .s1) (.lst (.ls' .s2 .states) .l1)

/-- The second: the rules' popped symbols against the alphabet. -/
def sw2 : SwSite QLbl := swSite .s2 tblLetters (.lst (.ls' .s3 .states) .l1)

/-- The third: every target's control location against the declared states. -/
def sw3 : SwSite QLbl := swSite .s3 (tblStates .s3) (.lst (.ls' .s4 .states) .l1)

/-- The fourth: every edge's source state — a **tagged** key — against the declared states. -/
def sw4 : SwSite QLbl := swSite .s4 (tblStates .s4) (.lst (.ls' .s5 .states) .l1)

/-- The fifth: every edge's letter against the alphabet. -/
def sw5 : SwSite QLbl := swSite .s5 tblLetters5 (.lst (.ls' .s6 .states) .l1)

/-- The sixth: every obligation against the declared states, **and** carrying the `r` tag. -/
def sw6 : SwSite QLbl := swSite .s6 (tblStates .s6) (.lst (.ls' .s7 .dstates) LPos.l1)

/-- The ninth: every final state against the declared states. -/
def sw17 : SwSite QLbl := swSite .s17 (tblStates .s17) (.lst (.ls' .s18 .states) LPos.l1)

/-- The tenth: the queried root against the declared states, with the **untagged** verdict. -/
def sw18 : SwSite QLbl := swSite .s18 (tblStates .s18) (.sw .s18 .acc)

/-- **A deduplication scan's table**: the obligation list of the edge whose index the round's
prelude copies onto the skip countdown. The same site shape as the canonicality pass's, with
its own continuation — which is where the pass remembers, in the program counter, whether the
first edge had the state. -/
def tblPair (s : Sweep) : TblGenSite QLbl where
  park := .sw s .park
  rst2 := .sw s .rst2
  pre := .sw s .cdup
  tl1 := .sw s .tl1
  tl2 := .sw s .tl2
  cmp := cmpState s
  cont := .sw s .rvd

/-- **The canonicality round's table scan**: the table is the *checked edge's* obligation list,
so the prelude depends on the round — it copies the edge index onto the skip countdown and
walks the fields, skipping that many edges. The operation itself is unchanged: the key comes
back intact, the encoding comes back whole, and the flag counts the matches. -/
def tblCanon : TblGenSite QLbl where
  park := .sw .s7 .park
  rst2 := .sw .s7 .rst2
  pre := .sw .s7 .cdup
  tl1 := .sw .s7 .tl1
  tl2 := .sw .s7 .tl2
  cmp := cmpState .s7
  cont := .sw .s7 .rvd

/-! ## The canonicality round's counters

Three indices are live at once — which edge, which declared state, how far into that edge's
obligation list — so a round's counter state carries them all, besides the key and the flag the
scan uses. -/

/-- **A canonicality round's own counters**: the edge index, the declared-state index, the
cursor into that edge's obligations, the skip countdown, the scratch the indices are duplicated
through, and an inner list's remaining count. -/
def cnb (i j m sk bk n1 : Nat) : Ctr → List Unit
  | .idx => List.replicate i ()
  | .ix2 => List.replicate j ()
  | .cur => List.replicate m ()
  | .skip => List.replicate sk ()
  | .bk3 => List.replicate bk ()
  | .c1 => List.replicate n1 ()
  | _ => []

/-- **A canonicality round's counter state**: its own counters, the tagged key, the flag and the
outer list's remaining count. -/
def cst (i j m sk bk n1 key tag fl rem : Nat) : Ctr → List Unit :=
  wst (cnb i j m sk bk n1) key tag 0 0 0 0 0 0 fl rem

/-- **A round's entry state**: the three indices, with the countdown loaded from the
declared-state index. -/
def cent (i j m : Nat) : Ctr → List Unit := cst i j m j 0 0 0 0 0 0

/-! ## The lockstep walk, as a specification

What the canonicality pass decides, written as the walk the machine runs: the declared states
one at a time against one edge's obligation list, with a cursor into it. `Thms.cwalk_canon`
identifies it with `Saturation.canon`'s fixed point, so the pass's language is
`Checker.edgeOk`'s third conjunct and nothing else. -/

/-- **The lockstep walk**: at each declared state, membership in the obligation list decides
whether the cursor must advance — and when it does, the obligation there must be that state. -/
def cwalk (T : List (Nat ⊕ Nat)) : List (Nat ⊕ Nat) → Nat → Bool
  | [], m => decide (m = T.length)
  | q :: qs, m =>
      if q ∈ T then (if T[m]? = some q then cwalk T qs (m + 1) else false) else cwalk T qs m

/-! ## Canonical obligation lists, as a specification

What the machine does **not** decide: `Checker.edgeOk`'s third conjunct,
`e.targets = Saturation.canon q.states e.targets`, where `canon states T = states.filter (· ∈ T)`.
This is the walk a pass deciding it would run — the declared states and the obligation list
read together, with a membership test at each declared state — written as a specification so
the next slice has an exact target. `Thms.canonWalk_iff` proves it equivalent to the fixed
point, and `Thms.canon_dup` shows what the equation does **not** say: when the declared states
repeat, a canonical obligation list repeats with them, so canonicality is not "scope plus
`Nodup` plus sortedness". -/

/-- **The canonicality walk**: the declared states and the obligation list, read together. At
each declared state, the membership test decides whether the obligation list must have it
next. -/
def canonWalk (T : List (Nat ⊕ Nat)) : List (Nat ⊕ Nat) → List (Nat ⊕ Nat) → Bool
  | [], rest => rest.isEmpty
  | q :: qs, rest =>
      if q ∈ T then
        match rest with
        | [] => false
        | r :: rs => decide (r = q) && canonWalk T qs rs
      else canonWalk T qs rest

/-! ## The bounds -/

/-- One item of a subject list, skipped or checked: a dispatch, the compiled fields it is made
of, and — on the third sweep — a walk over its own targets. -/
def clStep (L : Nat) : Nat := (L + 1) * (2 * L + 2) + (8 * L + 12)

/-- Locating the item a round checks: the traversal's prefix and one step per item. -/
def clLoc (L : Nat) : Nat := (L + 2) * clStep L

/-- One round of a sweep: locating the item, the table scan, and the bookkeeping. -/
def clRound (L : Nat) : Nat := swRound L (clLoc L) (2 * L + 2)

/-- One sweep: a round per item, and the handover. -/
def clSweep (L : Nat) : Nat := (L + 1) * (clRound L + (3 * L + 4))

/-- **One canonicality round**: the declared state located, the membership scan with its
index-dependent prelude, the compare traversal with its own, and the bookkeeping. -/
def cnRound (L : Nat) : Nat :=
  4 * (L * (2 * L + 3)) + (L + 1) * (10 * L + 44) + (70 * L + 110)

/-- **The canonicality pass**: a round per declared state per edge, plus the round that finds
each edge's cursor even, and the handover. -/
def cnSweep (L : Nat) : Nat := (L + 1) * (L + 1) * cnRound L

/-- **One step of the deduplication pass**: a walk to one of the two edges and a scan of what
it finds there. Its shape is the canonicality round's, so its bound is too. -/
def ddStep (L : Nat) : Nat := cnRound L

/-- **One deduplication round**: the two walks and the two scans a declared state costs — one
of each per edge — and the bookkeeping between them. The source and letter tests cost no
more. -/
def ddRound (L : Nat) : Nat :=
  3 * (L * (2 * L + 3)) + 2 * ((L + 1) * (10 * L + 44)) + (60 * L + 120)

/-- **The deduplication pass**: a round per declared state per pair of edges, plus each pair's
source and letter tests, the pair bookkeeping and the handover. -/
def ddSweep (L : Nat) : Nat :=
  ((L + 4) * ((L + 4) * (L + 4)) + (L + 4) * (L + 4) + 1) * ddRound L

/-- **The machine's transition bound**: eight membership sweeps, the canonicality pass and the
deduplication pass, each round a traversal and a scan. -/
def clBound (L : Nat) : Nat := 8 * clSweep L + cnSweep L + ddSweep L + (10 * L + 20)

end Silmaril.Computability.Pds.Clause
