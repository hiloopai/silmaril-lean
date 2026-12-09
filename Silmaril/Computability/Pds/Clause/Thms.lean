module

public import Silmaril.Computability.Pds.Clause.Defs
import Silmaril.Proofs.Computability.Pds.Clause
import Silmaril.Proofs.Computability.Pds.Canon
import Silmaril.Proofs.Computability.Pds.Dedup
import Silmaril.Proofs.Computability.Pds.Final

public section

namespace Silmaril.Computability.Pds.Clause

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Turing

/-! ## The decision -/

/-- **The machine decides `Checker.valid` on every bit string.** It halts within
`clBound |bits|` transitions — a uniform explicit polynomial in the input length — and accepts
**iff** the bits are a complete query encoding (the decoder's own full-input syntax check,
so malformed and trailing input are rejected) whose query is valid (`clLang_valid`).

On acceptance the **encoding is intact** on the input stack with every counter clear — the
configuration a further clause's first pass expects, so `Pass.seq` extends this machine. -/
theorem clReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
          = some c ∧
        Halted clProgram c ∧ (accepts c = true ↔ clLang bs = true) ∧
        (accepts c = true → c = hlt .accept bs [] noCtr) :=
  Proofs.Computability.Pds.Final.clReader_decides bs

/-- **The validator, on coded token strings**: the machine halts within the bound and accepts
**exactly** the encodings of valid queries, with the encoding intact at acceptance. -/
theorem clReader_valid (ts : List Tok) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound (tokensBits ts).length ∧
      runSteps clProgram j
          (cfg .start (QLbl.lst ListSite.states LPos.l1) (tokensBits ts) [] noCtr) = some c ∧
        Halted clProgram c ∧
        (accepts c = true ↔ ∃ q : Query, Encode.decQuery ts = some q ∧ Checker.valid q = true) ∧
        (accepts c = true → c = hlt .accept (tokensBits ts) [] noCtr) :=
  Proofs.Computability.Pds.Final.clReader_valid ts

/-- **The accepted input is the encoding, ready to run on**: when the conjunction holds the
machine halts accepting with the bits it was given back on the input stack and every counter
clear — the configuration a solver pass would be handed. -/
theorem clReady {bs : List Bool} (h : clLang bs = true) :
    ∃ (j : Nat), j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        = some (hlt .accept bs [] noCtr) :=
  Proofs.Computability.Pds.Final.clReady h

/-- **The ten passes, composed**, as the interface a further pass is wired to: from the first
sweep's entry the machine either reaches the tenth sweep's exit with **exactly** the
configuration it was given — the encoding on the input stack, every counter clear — or halts
rejecting. `Table.Pass.seq` takes this and a further `Pass` to their conjunction; the
acceptance clause at `.sw .s18 .acc` is the one clause a continuation would replace. -/
theorem clPassAll {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s1 .states) LPos.l1) (QLbl.sw .s18 .acc)
      (8 * clSweep bs.length + cnSweep bs.length + ddSweep bs.length) (clLang bs) :=
  Proofs.Computability.Pds.Final.clPassAll h

/-- The machine's initial configuration is `Turing.initList`'s, so it starts directly on a bit
string. -/
theorem clReader_initList (bs : List Bool) :
    Turing.initList clReader bs = cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr :=
  Proofs.Computability.Pds.Grammar.queryReader_initList bs

/-! ## The clause, at the source level -/

/-- **The rules clause is `Checker.ruleOk` for every rule** of the query the tuple denotes. -/
theorem tupleClause_rulesClause (t : QueryTuple) : tupleClause t = rulesClause (toQuery t) :=
  Proofs.Computability.Pds.Clause.tupleClause_rulesClause t

/-- **And the edge clause is the edge clause** of that query: each edge's source and letter
declared, and each obligation a declared **auxiliary** state. -/
theorem tupleEdges_edgeClause (t : QueryTuple) : tupleEdges t = edgeClause (toQuery t) :=
  Proofs.Computability.Pds.Clause.tupleEdges_edgeClause t

/-- The edge clause is what the last three sweeps decide. -/
theorem tupleEdges_eq (t : QueryTuple) :
    tupleEdges t =
      (((t.2.2.2.1.flatMap esrcKeys).all fun k => decide (k ∈ t.1)) &&
        ((t.2.2.2.1.flatMap eletKeys).all fun k => decide (idxOf k ∈ t.2.1)) &&
          ((t.2.2.2.1.flatMap eobKeys).all fun k => decide (k ∈ t.1) && k.isRight)) :=
  Proofs.Computability.Pds.Clause.tupleEdges_eq t

/-- The rules clause is what the first three sweeps decide: the rules' sources, their popped
symbols, and the control locations of all their targets. -/
theorem tupleClause_eq (t : QueryTuple) :
    tupleClause t =
      (((t.2.2.1.flatMap srcKeys).all fun k => decide (k ∈ t.1)) &&
        ((t.2.2.1.flatMap popKeys).all fun k => decide (idxOf k ∈ t.2.1)) &&
          ((t.2.2.1.flatMap locKeys).all fun k => decide (k ∈ t.1))) :=
  Proofs.Computability.Pds.Clause.tupleClause_eq t

/-- **The machine's language, in source terms**: all six clauses. -/
theorem clLang_iff (bs : List Bool) :
    clLang bs = true ↔
      ∃ t : QueryTuple, specQuery bs = some (t, []) ∧
        rulesClause (toQuery t) = true ∧ edgeClause (toQuery t) = true ∧
          canonClause (toQuery t) = true ∧ nodupClause (toQuery t) = true ∧
            finalClause (toQuery t) = true ∧ rootClause (toQuery t) = true :=
  Proofs.Computability.Pds.Final.clLang_iff bs

/-- **On coded token strings it is a condition on the decoded query**: the string decodes, and
every rule of the query it decodes to satisfies `Checker.ruleOk`, every edge the edge clause,
every obligation list is canonical, the edges are pairwise told apart, every final state is
declared and the queried root is a declared control root. -/
theorem clLang_tokensBits (ts : List Tok) :
    clLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ rulesClause q = true ∧
        edgeClause q = true ∧ canonClause q = true ∧ nodupClause q = true ∧
          finalClause q = true ∧ rootClause q = true :=
  Proofs.Computability.Pds.Final.clLang_tokensBits ts

/-! ## The final states and the queried root -/

/-- **The ninth pass: every final state is a declared state.** The generic sweep at the final
states list, whose traversal reads the whole edges list as a compiled field to reach it. -/
theorem pass9 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s17 .states) LPos.l1)
      (QLbl.lst (.ls' .s18 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.2.2.1.flatMap finKeys).all fun k => decide (k ∈ t.1)) :=
  Proofs.Computability.Pds.Final.pass9 h

/-- **The tenth pass: the queried state is a declared control root.** One round, one key, and a
verdict that also tests that the key's tag is **empty** — which is `Sum.isLeft`. -/
theorem pass10 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s18 .states) LPos.l1) (QLbl.sw .s18 .acc)
      (clSweep bs.length)
      (([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)).all fun k => k.isLeft && decide (k ∈ t.1)) :=
  Proofs.Computability.Pds.Final.pass10 h

/-- The final-states clause is what the ninth sweep decides. -/
theorem tupleFinal_eq (t : QueryTuple) :
    tupleFinal t = (t.2.2.2.2.1.flatMap finKeys).all fun k => decide (k ∈ t.1) :=
  Proofs.Computability.Pds.Final.tupleFinal_eq t

/-- And the root clause is what the tenth decides. -/
theorem tupleRoot_eq (t : QueryTuple) :
    tupleRoot t
      = (([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)).all fun k => k.isLeft && decide (k ∈ t.1)) :=
  Proofs.Computability.Pds.Final.tupleRoot_eq t

/-- The final-states clause on the tuple is the clause of the query it denotes. -/
theorem tupleFinal_finalClause (t : QueryTuple) : tupleFinal t = finalClause (toQuery t) :=
  Proofs.Computability.Pds.Final.tupleFinal_finalClause t

/-- And so is the root clause. -/
theorem tupleRoot_rootClause (t : QueryTuple) : tupleRoot t = rootClause (toQuery t) :=
  Proofs.Computability.Pds.Final.tupleRoot_rootClause t

/-! ## Deduplication, as a clause -/

/-- **The eighth pass: the edges are pairwise told apart.** Every two distinct positions of the
edges list are compared — the whole source (tag and index), the letter, and then, one declared
state per round, which of the two obligation lists it belongs to. One bit per round is all the
pass has to remember, and it remembers it in the program counter: two site copies of the second
edge's scan, one for each answer. -/
theorem pass8 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.sw .s13 .kini) (QLbl.lst (.ls' .s17 .states) LPos.l1)
      (ddSweep bs.length) (tupleNodup t) :=
  Proofs.Computability.Pds.Dedup.pass8 h

/-- **`Checker.valid`, split** into the edges' and rules' clauses and the last two conjuncts
the ninth and tenth passes decide; `valid_iff_clauses` is the six clauses together. -/
theorem valid_eq (q : Query) :
    Checker.valid q = (validEdgesRules q && q.final.all (fun x => decide (x ∈ q.states)) &&
      q.queryState.isLeft && decide (q.queryState ∈ q.states)) :=
  Proofs.Computability.Pds.Dedup.valid_eq q

/-- **`Checker.valid` is the machine's six clauses.** The edges' conjunct splits into the
membership clause and canonicality (`edgesOk_iff`), and on canonical obligation lists the
pairwise test **is** `q.edges.Nodup` (`nodupClause_canon`). -/
theorem valid_iff_clauses (q : Query) :
    Checker.valid q = true ↔ rulesClause q = true ∧ edgeClause q = true ∧
      canonClause q = true ∧ nodupClause q = true ∧ finalClause q = true ∧
      rootClause q = true :=
  Proofs.Computability.Pds.Final.valid_iff_clauses q

/-- **The machine's language is `Checker.valid`, exactly.** -/
theorem clLang_valid (bs : List Bool) :
    clLang bs = true ↔
      ∃ t : QueryTuple, specQuery bs = some (t, []) ∧ Checker.valid (toQuery t) = true :=
  Proofs.Computability.Pds.Final.clLang_valid bs

/-- **On coded token strings**: the string decodes, and the query it decodes to is valid. -/
theorem clLang_tokensBits_valid (ts : List Tok) :
    clLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ Checker.valid q = true :=
  Proofs.Computability.Pds.Final.clLang_tokensBits_valid ts

/-- **Every valid query's encoding is accepted.** -/
theorem clLang_of_valid {ts : List Tok} {q : Query} (hq : Encode.decQuery ts = some q)
    (h : Checker.valid q = true) : clLang (tokensBits ts) = true :=
  Proofs.Computability.Pds.Final.clLang_of_valid hq h

/-- **The pass's test is inequality**, for canonical edges — which is why the composite
machine's language is `q.edges.Nodup`. -/
theorem pairDiff_ne (S : List (Nat ⊕ Nat)) (e e' : Saturation.Edge (Nat ⊕ Nat) Nat)
    (hc : e.targets = Saturation.canon S e.targets)
    (hc' : e'.targets = Saturation.canon S e'.targets) :
    pairDiff S e e' = true ↔ e ≠ e' :=
  Proofs.Computability.Pds.Dedup.pairDiff_ne S e e' hc hc'

/-- **The deduplication clause is `Nodup`** on canonical obligation lists — which the seventh
pass guarantees, so the composite machine's language is `q.edges.Nodup` exactly. -/
theorem nodupClause_canon {q : Query} (h : canonClause q = true) :
    nodupClause q = decide q.edges.Nodup :=
  Proofs.Computability.Pds.Dedup.nodupClause_canon h

/-- **Membership decides a canonical list**: two canonical obligation lists containing the same
declared states are equal — order and multiplicity included, because `canon` fixes both. -/
theorem canon_eq_of_mem {S T T' : List (Nat ⊕ Nat)} (hc : T = Saturation.canon S T)
    (hc' : T' = Saturation.canon S T') (hmem : ∀ x ∈ S, (x ∈ T ↔ x ∈ T')) : T = T' :=
  Proofs.Computability.Pds.Dedup.canon_eq_of_mem hc hc' hmem

/-- The deduplication clause on the tuple is the clause on the query it denotes. -/
theorem tupleNodup_nodupClause (t : QueryTuple) : tupleNodup t = nodupClause (toQuery t) :=
  Proofs.Computability.Pds.Dedup.tupleNodup_nodupClause t

/-- **Every valid query satisfies it**: it is `Checker.valid`'s first conjunct. -/
theorem nodupClause_of_valid {q : Query} (h : Checker.valid q = true) : nodupClause q = true :=
  Proofs.Computability.Pds.Dedup.nodupClause_of_valid h

/-- **The canonicality clause is `Checker.edgeOk`'s third conjunct** for every edge of the
query the tuple denotes. -/
theorem tupleCanon_canonClause (t : QueryTuple) : tupleCanon t = canonClause (toQuery t) :=
  Proofs.Computability.Pds.Canon.tupleCanon_canonClause t

/-- **And it is the lockstep walk**, edge by edge: `cwalk` is what the pass runs. -/
theorem cwalk_tupleCanon (t : QueryTuple) :
    tupleCanon t = t.2.2.2.1.all fun e => cwalk e.2.2 t.1 0 :=
  Proofs.Computability.Pds.Canon.cwalk_tupleCanon t

/-- **The walk decides the conjunct exactly**: with the cursor at zero it is
`T = Saturation.canon states T`, order and multiplicity included. -/
theorem cwalk_canon (T states : List (Nat ⊕ Nat)) :
    cwalk T states 0 = decide (T = Saturation.canon states T) :=
  Proofs.Computability.Pds.Canon.cwalk_canon T states

/-- **Every valid query satisfies the canonicality clause.** -/
theorem canonClause_of_valid {q : Query} (h : Checker.valid q = true) : canonClause q = true :=
  Proofs.Computability.Pds.Canon.canonClause_of_valid h

/-- **Every valid query satisfies the rules clause**: it is `Checker.valid`'s rules
conjunct. -/
theorem rulesClause_of_valid {q : Query} (h : Checker.valid q = true) : rulesClause q = true :=
  Proofs.Computability.Pds.Clause.rulesClause_of_valid h

/-- **And the edge clause**: its source and letter conditions are `Checker.edgeOk`'s first two
conjuncts, its `isRight` test is `edgeOk`'s fourth (`Checker.edgeNoRoot`), and the obligations'
scope **follows from** `edgeOk`'s canonicality conjunct — it is not that conjunct. -/
theorem edgeClause_of_valid {q : Query} (h : Checker.valid q = true) : edgeClause q = true :=
  Proofs.Computability.Pds.Clause.edgeClause_of_valid h

/-! ## Canonicality, as a specification

`Checker.edgeOk`'s third conjunct — `e.targets = Saturation.canon q.states e.targets`, where
`canon states T = states.filter (· ∈ T)` — is **not** decided by this machine. These are its
consequences, which is why a valid query is still accepted, and an exact characterization for
the pass that would decide it. -/

/-- **Canonicality implies scope**: every obligation of a canonical list is declared. The
converse fails, so this machine's obligation check is strictly weaker than the conjunct. -/
theorem canon_subset (states T : List (Nat ⊕ Nat)) (h : T = Saturation.canon states T) :
    ∀ x ∈ T, x ∈ states :=
  Proofs.Computability.Pds.Clause.canon_subset states T h

/-- A canonical list is a **sublist** of the declared states: the conjunct fixes the order. -/
theorem canon_sublist (states T : List (Nat ⊕ Nat)) (h : T = Saturation.canon states T) :
    T.Sublist states :=
  Proofs.Computability.Pds.Clause.canon_sublist states T h

/-- And it is **not** duplicate-free in general: when the declared states repeat, a canonical
obligation list repeats with them — so canonicality is not scope plus `Nodup` plus
sortedness. -/
theorem canon_dup :
    ∃ (states T : List (Nat ⊕ Nat)), T = Saturation.canon states T ∧ ¬ T.Nodup :=
  Proofs.Computability.Pds.Clause.canon_dup

/-- **The canonicality walk is the fixed point.** Reading the declared states and the
obligation list together, with a membership test at each declared state, decides
`T = canon states T` exactly — duplicate declared states included. This is the specification
of the next concrete pass: a scan of the obligation list per declared state, with the
obligation list consumed in lockstep. -/
theorem canonWalk_iff (T states rest : List (Nat ⊕ Nat)) :
    canonWalk T states rest = true ↔ rest = Saturation.canon states T :=
  Proofs.Computability.Pds.Clause.canonWalk_iff T states rest

/-! ## The three passes

Each sweep is a `Table.Pass`: it hands the next the configuration it was given, or rejects.
`Table.Pass.seq` composes them and `Table.Pass.decides` turns the composite into a decision —
which is all the wiring of this machine is. -/

/-- **The first sweep**: every rule's source is a declared state. -/
theorem pass1 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s1 .states) LPos.l1)
      (QLbl.lst (.ls' .s2 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.1.flatMap srcKeys).all fun k => decide (k ∈ t.1)) :=
  Proofs.Computability.Pds.Clause.pass1 h

/-- **The second**: every rule's popped symbol is a declared letter — the same traversal, a
different key, and the **alphabet** as the table. -/
theorem pass2 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s2 .states) LPos.l1)
      (QLbl.lst (.ls' .s3 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.1.flatMap popKeys).all fun k => decide (idxOf k ∈ t.2.1)) :=
  Proofs.Computability.Pds.Clause.pass2 h

/-- **The third**: every target of every rule has a declared control location. The dispatch is
**inside** a rule, at each target, with the same global skip countdown. -/
theorem pass3 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s3 .states) LPos.l1)
      (QLbl.lst (.ls' .s4 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.1.flatMap locKeys).all fun k => decide (k ∈ t.1)) :=
  Proofs.Computability.Pds.Clause.pass3 h

/-- **The fourth**: every edge's source state is declared. The key is a **serialized state**,
read with the tallying state field, so a control root and an auxiliary state with the same
index are different keys. -/
theorem pass4 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s4 .states) LPos.l1)
      (QLbl.lst (.ls' .s5 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.2.1.flatMap esrcKeys).all fun k => decide (k ∈ t.1)) :=
  Proofs.Computability.Pds.Clause.pass4 h

/-- **The fifth**: every edge's letter is declared — the alphabet as the table again. -/
theorem pass5 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s5 .states) LPos.l1)
      (QLbl.lst (.ls' .s6 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.2.1.flatMap eletKeys).all fun k => decide (idxOf k ∈ t.2.1)) :=
  Proofs.Computability.Pds.Clause.pass5 h

/-- **The sixth**: every obligation of every edge is a declared state **and** carries the `r`
tag. The dispatch is inside an edge, and the second test is the key's own tag — which is
`Checker.edgeNoRoot` for that obligation, decided with no second scan. -/
theorem pass6 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s6 .states) LPos.l1)
      (QLbl.lst (.ls' .s7 .dstates) LPos.l1) (clSweep bs.length)
      ((t.2.2.2.1.flatMap eobKeys).all fun k => decide (k ∈ t.1) && k.isRight) :=
  Proofs.Computability.Pds.Clause.pass6 h

/-- **The seventh pass: every edge's obligation list is canonical.** The declared states are
walked one at a time against the checked edge's obligation list and a cursor into it: at each
declared state a membership scan decides whether the cursor must advance, and when it does, the
obligation there must be that state — tag included. When the states run out the cursor must come
out **even** with the list, which is the conjunct's count condition. This is
`Checker.edgeOk`'s third conjunct exactly, for every edge. -/
theorem pass7 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s7 .dstates) LPos.l1) (QLbl.sw .s13 .kini)
      (cnSweep bs.length) (tupleCanon t) :=
  Proofs.Computability.Pds.Canon.pass7 h

/-! ## The canonicality pass's own machinery

Two operations, framed over the round's three indices — which is what lets a scan be called
from inside a nested walk — and reusable: the table is the *checked edge's* obligation list,
and the compare reads the obligation **at the cursor**. A deduplication pass would call the
second at two cursors instead of one. -/

/-- **A table scan whose table is one edge's obligation list**: the prelude copies the index on
`cdup` onto the skip countdown and walks the fields, so *which* table is scanned depends on the
round — and the operation is generic in the **site copy**, so a pass that scans two edges in a
round instantiates it twice. The key comes back intact, the encoding comes back whole, and the
flag counts the matches. -/
theorem b_scan (s : Sweep) (hs6 : s ≠ .s6) (hs1 : s ≠ .s1) (hs2 : s ≠ .s2) (hs3 : s ≠ .s3)
    (hexit : (fRules s).exit = QLbl.lst (.ls' s .edges) LPos.l1)
    (hl2 : clProgram (QLbl.lst (.ls' s .edges) LPos.l2)
      = numSecondCtr .c0 (QLbl.lst (.ls' s .edges) LPos.l1)
        (QLbl.lst (.ls' s .edges) LPos.loop))
    (hdsp : clProgram (QLbl.sw s .edsp) = loopCtr .skip (QLbl.tag (.st' s .es) NPos.p1)
      (QLbl.tag (.st' s .qes) NPos.p1))
    (hloop : clProgram (QLbl.lst (.ls' s .edges) LPos.loop)
      = loopCtr .c0 (QLbl.sw s .edsp) (QLbl.sw s .exh))
    (hqen : numCont (.sn' s .qen) = QLbl.num (.sn' s .qew) NPos.p1)
    (hqc0 : clProgram (QLbl.sw s .qc0) = clearStmt .c0 (QLbl.sw s .qc0) (QLbl.sw s .tl1))
    (htbl : TblGenOk clProgram (tblPair s) encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf)
    {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (k : Nat ⊕ Nat) (hk : idxOf k ≤ bs.length) (ix : Nat)
    (hixle : ix ≤ bs.length)
    (hdup : RunsTo clProgram (2 * ix + 2)
      (cfg .start (QLbl.sw s .cdup) bs [] (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0))
      (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs []
        (cst i j m ix 0 0 (idxOf k) (tagOf k) 0 0)))
    (e : EdgeTuple) (he : t.2.2.2.1[ix]? = some e) (inp o : List Bool)
    (hsplit : o.reverse ++ inp = bs) :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (14 * bs.length + 10)
        + (bs.length + 1) * (10 * bs.length + 44) + (5 * bs.length + 5) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw s .park) inp o (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0))
        (cfg .start (QLbl.sw s .rvd) [] bs.reverse
          (cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k e.2.2) 0)) :=
  Proofs.Computability.Pds.Canon.b_scan s hs6 hs1 hs2 hs3 hexit hl2 hdsp hloop hqen hqc0 htbl
    h i j m k hk ix hixle hdup e he inp o hsplit

/-- **The lockstep compare**: with the key tallied and one tick on the flag, the compare
traversal reads the obligation **at the cursor** and the flag comes back saying whether it is
the key — index and tag — with the encoding whole and the three indices untouched. -/
theorem c_hit {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (k : Nat ⊕ Nat) (hk : idxOf k ≤ bs.length) (e : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (ob : Nat ⊕ Nat) (hob : e.2.2[m]? = some ob) :
    ∃ (p : Nat), p ≤ 2 * (bs.length * (2 * bs.length + 3)) + (34 * bs.length + 60) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse
          (cst i j m 0 0 0 (idxOf k) (tagOf k) 1 0))
        (cfg .start (QLbl.sw .s8 .rvd) [] bs.reverse
          (cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k [ob]) 0)) :=
  Proofs.Computability.Pds.Canon.c_hit h i j m k hk e he ob hob

/-- **The machine decides `Checker.valid`'s edges conjunct in full**: the clause the membership
sweeps decide and the clause the canonicality pass decides are, together, `Checker.edgeOk` for
every edge — the obligations' scope the first one tests is implied by canonicality, and its tag
test **is** `Checker.edgeNoRoot`. -/
theorem edgesOk_iff (q : Query) :
    (edgeClause q && canonClause q) = q.edges.all (Checker.edgeOk q.states q.letters) :=
  Proofs.Computability.Pds.Canon.edgesOk_iff q

/-! ## What the sweeps are built from -/

/-- **The machine reads the query**: only the finish and the reserved `sw` labels differ from
`queryProgram`, so the decoder and the traversals are the compiler's own. -/
theorem readsQuery_cl : ReadsQuery clProgram :=
  Proofs.Computability.Pds.Clause.readsQuery_cl

/-- The declared-states table, for the sweeps that scan it. -/
theorem tblStates_ok (s : Sweep)
    (hs : s = .s1 ∨ s = .s3 ∨ s = .s4 ∨ s = .s6 ∨ s = .s17 ∨ s = .s18) :
    TblGenOk clProgram (tblStates s) encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf :=
  Proofs.Computability.Pds.Clause.tblStates_ok s hs

/-- The alphabet table, with the states field as its prelude — the operation's table
selection, used by the second and fifth sweeps. -/
theorem tblLettersAt_ok (s : Sweep) (hs : s = .s2 ∨ s = .s5) :
    TblGenOk clProgram (tblLettersAt s) encNum (fun n => 2 * n + 2) id (fun _ => 0) :=
  Proofs.Computability.Pds.Clause.tblLettersAt_ok s hs

/-- A sweep's traversal prefix: the declared states and letters re-read, the rule count
loaded. -/
theorem clPassA (s : Sweep) {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) (i sk : Nat) (o : List Bool) :
    ∃ (j : Nat) (c x y : List Bool),
      j ≤ 4 * bs.length + 2 ∧ bs = c ++ x ∧ t.2.2.1.length ≤ bs.length ∧
      decCountB (fRule s).spec t.2.2.1.length x = some (t.2.2.1, y) ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs o (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .rules) LPos.loop) x (c.reverse ++ o)
          (loc i sk 0 t.2.2.1.length 0)) :=
  Proofs.Computability.Pds.Clause.clPassA s h i sk o

/-- Skipping an edge, on the sweeps that dispatch at the edges list: the compiled edge
field. -/
theorem skipEdge (s : Sweep) (hs : s ≠ .s6) (L : Nat)
    (hdsp0 : clProgram (QLbl.sw s .dsp)
      = loopCtr .skip (QLbl.tag (.st' s .es) NPos.p1) (QLbl.sw s .kt1))
    (e : EdgeTuple) (x x' o : List Bool) (sk rem i : Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fEdge s).spec x = some (e, x')) :
    ∃ (j : Nat) (c : List Bool), j ≤ 2 * L + 1 ∧ x = c ++ x' ∧ RunsTo clProgram j
      (cfg .start (QLbl.sw s .dsp) x o (loc i (sk + 1) 0 rem 0))
      (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x' (c.reverse ++ o)
        (loc i sk 0 rem 0)) :=
  Proofs.Computability.Pds.Clause.skipEdge s hs L hdsp0 e x x' o sk rem i hxL hrem hspec

/-- Reading an edge's source as a **tagged** key: the tallying state field puts its tag on
`keyTag` and its index on `key`. -/
theorem teeESrc (L : Nat) (e : EdgeTuple) (x x' o : List Bool) (sk rem i : Nat)
    (k : Nat ⊕ Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fEdge .s4).spec x = some (e, x')) (hki : (esrcKeys e)[sk]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ 2 * L + 6 ∧ x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.sw .s4 .dsp) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.sw .s4 .park) inp (c.reverse ++ o)
          (locT i 0 0 0 (idxOf k) (tagOf k))) :=
  Proofs.Computability.Pds.Clause.teeESrc L e x x' o sk rem i k hxL hrem hspec hki

/-- Locating an obligation **inside** an edge, on the sixth sweep, read as a tagged key. -/
theorem s6_locateOb (L i rem : Nat) (os : List (Nat ⊕ Nat)) (x y o : List Bool) (sk : Nat)
    (k : Nat ⊕ Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hc : decCountB (fEOb .s6).spec os.length x = some (os, y)) (hk : os[sk]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ os.length * (2 * L + 3) + (2 * L + 7) ∧
      x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' .s6 .etargets) LPos.loop) x o
          (locI i sk 0 os.length rem 0))
        (cfg .start (QLbl.sw .s6 .park) inp (c.reverse ++ o)
          (locT i 0 0 0 (idxOf k) (tagOf k))) :=
  Proofs.Computability.Pds.Clause.s6_locateOb L i rem os x y o sk k hxL hrem hc hk

end Silmaril.Computability.Pds.Clause
