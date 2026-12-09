module

public import Silmaril.Computability.Pds.Table.Defs
import Silmaril.Proofs.Computability.Pds.Table

public section

namespace Silmaril.Computability.Pds.Table

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Turing

/-! ## The operation

A bounded table scan that a field loop can call: the key is preserved, the encoding comes back
intact, the matches are counted, and **every other counter is untouched** — the base of the
counter state is arbitrary, which is what lets the caller keep its own traversal index. -/

/-- **The table scan, as an operation.** For any machine carrying the site's statements: from
anywhere in a traversal (`o.reverse ++ inp = bs` is the cursor), with the key tallied, the rest
of the encoding is parked, the encoding restored, the declared-states table scanned, and the
operation returns **to its continuation** with the key intact, the whole encoding reversed on
the output stack and the flag increased by exactly the number of matches. -/
theorem table_scan_run {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {base : Ctr → List Unit}
    (site : TblSite Λ) (hs : TblOk M site) (k : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat))
    (bs r1 inp o : List Bool) (hdec : bs = encNum ss.length ++ (elemsBitsOf ss ++ r1))
    (hsplit : o.reverse ++ inp = bs) (fl : Nat) :
    ∃ (j : Nat), j ≤ 5 * bs.length + 5 + scanBound (idxOf k) ss ∧
      RunsTo M j (cfg .start site.park inp o (wkey base k fl 0))
        (cfg .start site.cont [] bs.reverse (wkey base k (fl + countMatches k ss) 0)) :=
  Proofs.Computability.Pds.Table.table_scan_run site hs k ss bs r1 inp o hdec hsplit fl

/-- This machine's instance of the operation — every hypothesis `rfl`. -/
theorem tabSite_ok : TblOk tabProgram tabSite :=
  Proofs.Computability.Pds.Table.tabSite_ok

/-- Its comparison pipeline is [the work stacks'](../Work/Defs.lean) scan interface. -/
theorem tabScan_ok : ScanOk tabProgram tabScan :=
  Proofs.Computability.Pds.Table.tabScan_ok

/-! ## The round traversal

The machine agrees with `queryProgram` at every label of the grammar, so the decoder — and the
site-indexed copy of the first three fields a round re-runs — is the compiler's own. -/

/-- **The machine reads the query.** -/
theorem readsQuery_tab : ReadsQuery tabProgram :=
  Proofs.Computability.Pds.Table.readsQuery_tab

theorem fRStates_valid : Valid tabProgram fRStates :=
  Proofs.Computability.Pds.Table.fRStates_valid

theorem fRLetters_valid : Valid tabProgram fRLetters :=
  Proofs.Computability.Pds.Table.fRLetters_valid

/-- **A skipped rule is read by the compiled rule field**, whose exit is the subject list's
loop — so skipping one item costs the loop step, the dispatch step and the field. -/
theorem fRRule_valid : Valid tabProgram fRRule :=
  Proofs.Computability.Pds.Table.fRRule_valid

/-- **Locating the item a round checks**: the dispatcher skips `sk` items with that field and
reads item `sk`'s source as the key, leaving the scan's entry configuration. -/
theorem locate_run (ix : Nat) (as : List RuleTuple) (sk : Nat) (r : RuleTuple)
    (x y o : List Bool) (hc : decCountB fRRule.spec as.length x = some (as, y))
    (hr : as[sk]? = some r) :
    ∃ (j : Nat) (c inp : List Bool),
      j ≤ 3 * x.length + 3 * as.length + 6 ∧ x = c ++ inp ∧ 2 * r.1 + 2 ≤ x.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rrules LPos.loop) x o (loc ix sk 0 as.length 0))
        (cfg .start (QLbl.val VPos.park) inp (c.reverse ++ o) (loc ix 0 0 0 r.1)) :=
  Proofs.Computability.Pds.Table.locate_run ix as sk r x y o hc hr

/-! ## One round -/

/-- **A round whose item is declared advances the index** and leaves the encoding exactly as
it found it — the next round's entry configuration. -/
theorem round_pass {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (ix : Nat) (r : RuleTuple) (hr : t.2.2.1[ix]? = some r)
    (hmem : (Sum.inl r.1 : Nat ⊕ Nat) ∈ t.1) :
    ∃ (j : Nat), j ≤ roundBound bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0))
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc (ix + 1) (ix + 1) 0 0 0)) :=
  Proofs.Computability.Pds.Table.round_pass h ix r hr hmem

/-- **A round whose item is not declared rejects**, immediately — no failure counter. -/
theorem round_fail {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (ix : Nat) (r : RuleTuple) (hr : t.2.2.1[ix]? = some r)
    (hmem : (Sum.inl r.1 : Nat ⊕ Nat) ∉ t.1) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ roundBound bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0)) c ∧
      Halted tabProgram c ∧ accepts c = false :=
  Proofs.Computability.Pds.Table.round_fail h ix r hr hmem

/-- **The last round**: the index has caught up with the rules, every one is read plainly, and
the machine accepts with the whole encoding reversed on the output stack. -/
theorem round_exh {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) (ix : Nat)
    (hix : t.2.2.1.length ≤ ix) :
    ∃ (j : Nat) (cs : Ctr → List Unit), j ≤ roundBound bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0))
        (hlt .accept [] bs.reverse cs) :=
  Proofs.Computability.Pds.Table.round_exh h ix hix

/-- **The rounds**, as one induction: the machine halts, and accepts exactly when every rule
from the current index on has a declared source. -/
theorem rounds_run {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (n ix : Nat) (hn : t.2.2.1.length ≤ ix + n) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ (n + 1) * roundBound bs.length ∧
      runSteps tabProgram j
          (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0)) = some c ∧
        Halted tabProgram c ∧
        (accepts c = true ↔
          (t.2.2.1.drop ix).all (fun r => decide ((Sum.inl r.1 : Nat ⊕ Nat) ∈ t.1)) = true) ∧
        (accepts c = true → ∃ cs : Ctr → List Unit, c = hlt .accept [] bs.reverse cs) :=
  Proofs.Computability.Pds.Table.rounds_run h n ix hn

/-! ## The decision -/

/-- **The machine decides the rules-source conjunct of a complete query encoding.** On every
bit string it halts within `tabBound |bits|` transitions — cubic in the input length — and
accepts **iff** the bits are a complete query encoding (the decoder's own full-input syntax
check) every one of whose rules has a declared source state. On acceptance the **encoding is
intact**, reversed on the output stack, with the input stack empty — the handover a further
conjunct starts from. -/
theorem tabReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ tabBound bs.length ∧
      runSteps tabProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
          = some c ∧
        Halted tabProgram c ∧ (accepts c = true ↔ tabLang bs = true) ∧
        (accepts c = true → ∃ cs : Ctr → List Unit, c = hlt .accept [] bs.reverse cs) :=
  Proofs.Computability.Pds.Table.tabReader_decides bs

/-- The machine's initial configuration is `Turing.initList`'s, so `Turing.initList` starts it
directly on a bit string. -/
theorem tabReader_initList (bs : List Bool) :
    Turing.initList tabReader bs = cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr :=
  Proofs.Computability.Pds.Table.tabReader_initList bs

/-! ## Passes, and how they compose

A **pass** reads the whole encoding and either hands the next pass exactly the configuration it
was given — the encoding on the input stack, every counter clear — or halts in `reject`. That
is all a validator's wiring needs: name the passes and compose. -/

/-- **Two passes in sequence decide their conjunction.** -/
theorem Pass.seq {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {bs : List Bool} {e1 e2 e3 : Λ}
    {B1 B2 : Nat} {P Q : Bool} (h1 : Pass M bs e1 e2 B1 P) (h2 : Pass M bs e2 e3 B2 Q) :
    Pass M bs e1 e3 (B1 + B2) (P && Q) :=
  Proofs.Computability.Pds.Table.Pass.seq h1 h2

/-- A pass's bound may be weakened to a common one. -/
theorem Pass.mono {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {bs : List Bool} {e1 e2 : Λ}
    {B B' : Nat} {P : Bool} (h : Pass M bs e1 e2 B P) (hB : B ≤ B') : Pass M bs e1 e2 B' P :=
  Proofs.Computability.Pds.Table.Pass.mono h hB

/-- **A pass that accepts at the end decides its condition**, and on acceptance the encoding is
intact on the input stack with every counter clear. -/
theorem Pass.decides {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {bs : List Bool} {e1 eacc : Λ}
    {B : Nat} {P : Bool} (h : Pass M bs e1 eacc B P) (hacc : M eacc = acceptStmt) :
    ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ B + 1 ∧
      runSteps M j (cfg .start e1 bs [] (loc 0 0 0 0 0)) = some c ∧ Halted M c ∧
      (accepts c = true ↔ P = true) ∧
      (accepts c = true → c = hlt .accept bs [] (loc 0 0 0 0 0)) :=
  Proofs.Computability.Pds.Table.Pass.decides h hacc

/-! ## A sweep: one repeated check, generically

A sweep is a pass built from a table scan called from a traversal. Only **locating** the item a
round checks differs between checks, and that enters as two hypotheses — so a new condition is
a new traversal and nothing else. -/

/-- **A sweep is a pass.** The traversal enters through `hlocate`/`hexhaust` and the verdict
through `hgood`/`hbad`, so a new condition is a new traversal and a choice of verdict. The key
is **tagged**: a serialized state is as good a key as a bare number. -/
theorem sweep_pass {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α : Type} {enc : α → List Bool}
    {cost : α → Nat} {ix tg : α → Nat} (site : SwSite Λ) (hs : SwOk M site)
    (htbl : TblGenOk M site.tbl enc cost ix tg) (bs pre mid r1 : List Bool) (as : List α)
    (p : Nat) (hbs : bs = pre ++ mid)
    (hmid : mid = encNum as.length ++ (as.flatMap enc ++ r1))
    (hpre : ∀ (i ki ti : Nat), RunsTo M p (cfg .start site.tbl.pre bs [] (locT i 0 0 0 ki ti))
      (cfg .start site.tbl.tl1 mid pre.reverse (locT i 0 0 0 ki ti)))
    (hasle : as.length ≤ bs.length) (hitems : ∀ i ∈ as.map ix, i ≤ bs.length)
    (lb vb : Nat) (hvb : vb ≤ bs.length + 2) (ks : List (Nat ⊕ Nat))
    (ok : (Nat ⊕ Nat) → Bool) (hksle : ks.length ≤ bs.length)
    (hkle : ∀ k ∈ ks, idxOf k ≤ bs.length)
    (hgood : ∀ (i : Nat) (k : Nat ⊕ Nat), k ∈ ks → ok k = true →
      ∃ (j tt : Nat), j ≤ vb ∧ tt ≤ bs.length ∧ RunsTo M j
        (cfg .start site.rvd [] bs.reverse
          (vflT i (countHits (idxOf k) (tagOf k) ix tg as) (idxOf k) (tagOf k)))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 (idxOf k) tt)))
    (hbad : ∀ (i : Nat) (k : Nat ⊕ Nat), k ∈ ks → ok k = false →
      ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ vb ∧ RunsTo M j
        (cfg .start site.rvd [] bs.reverse
          (vflT i (countHits (idxOf k) (tagOf k) ix tg as) (idxOf k) (tagOf k))) c ∧
        Halted M c ∧ accepts c = false)
    (hlocate : ∀ (i : Nat) (k : Nat ⊕ Nat), ks[i]? = some k →
      ∃ (j : Nat) (inp o : List Bool), j ≤ lb ∧ o.reverse ++ inp = bs ∧
        RunsTo M j (cfg .start site.entry bs [] (loc i i 0 0 0))
          (cfg .start site.tbl.park inp o (locT i 0 0 0 (idxOf k) (tagOf k))))
    (hexhaust : ∃ (j : Nat) (inp o : List Bool), j ≤ lb ∧ o.reverse ++ inp = bs ∧
      RunsTo M j (cfg .start site.entry bs [] (loc ks.length ks.length 0 0 0))
        (cfg .start site.exh inp o (loc ks.length 0 0 0 0))) :
    Pass M bs site.entry site.next
      ((ks.length + 1) * (swRound bs.length lb p + (3 * bs.length + 4))) (ks.all ok) :=
  Proofs.Computability.Pds.Table.sweep_pass site hs htbl bs pre mid r1 as p hbs hmid hpre hasle
    hitems lb vb hvb ks ok hksle hkle hgood hbad hlocate hexhaust

/-- **The membership verdict**: a key in the table continues, one that is not rejects. -/
theorem verdict_plain {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} (site : SwSite Λ)
    (bs : List Bool) (hrvd : M site.rvd = flagContStmt site.clrF)
    (hclrF : M site.clrF = clearStmt .flag site.clrF site.clrK) (i m key tag : Nat) :
    (0 < m → ∃ (j : Nat), j ≤ m + 1 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 key tag))) ∧
    (m = 0 → ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ 1 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag)) c ∧ Halted M c ∧
      accepts c = false) :=
  Proofs.Computability.Pds.Table.verdict_plain site bs hrvd hclrF i m key tag

/-- **The membership-and-right-tag verdict**: the key must be in the table **and** carry the
`r` tag — which is `Checker.edgeNoRoot` for one obligation, decided from the tag the key was
read with, with no second scan. -/
theorem verdict_tagged {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} (site : SwSite Λ)
    (bs : List Bool) (rvdT : Λ) (hrvd : M site.rvd = flagContStmt rvdT)
    (hrvdT : M rvdT = flagContOn .keyTag site.clrF)
    (hclrF : M site.clrF = clearStmt .flag site.clrF site.clrK) (i m key tag : Nat) :
    ((0 < m ∧ 0 < tag) → ∃ (j : Nat) (tt : Nat), j ≤ m + 2 ∧ tt < tag ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 key tt))) ∧
    (¬ (0 < m ∧ 0 < tag) → ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ 2 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag)) c ∧ Halted M c ∧
      accepts c = false) :=
  Proofs.Computability.Pds.Table.verdict_tagged site bs rvdT hrvd hrvdT hclrF i m key tag

/-- **The membership-and-root verdict**: the key must be in the table **and** carry **no**
tag — which is `Sum.isLeft` for a serialized state, decided from the tag the key was read with,
with no second scan. `verdict_tagged`'s mirror, for the queried root. -/
theorem verdict_left {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} (site : SwSite Λ)
    (bs : List Bool) (rvdT : Λ) (hrvd : M site.rvd = flagContStmt rvdT)
    (hrvdT : M rvdT = emptyContOn .keyTag site.clrF)
    (hclrF : M site.clrF = clearStmt .flag site.clrF site.clrK) (i m key tag : Nat) :
    ((0 < m ∧ tag = 0) → ∃ (j : Nat), j ≤ m + 2 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 key 0))) ∧
    (¬ (0 < m ∧ tag = 0) → ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ 2 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag)) c ∧ Halted M c ∧
      accepts c = false) :=
  Proofs.Computability.Pds.Table.verdict_left site bs rvdT hrvd hrvdT hclrF i m key tag

/-- **Locating a key** in a subject list whose items may carry several of them — a rule's
targets, an edge's obligations — by the walk proved once here. -/
theorem locate_gen {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α : Type} (loop dsp park cont : Λ)
    (keys : α → List (Nat ⊕ Nat)) (spec : List Bool → Option (α × List Bool)) (L sb tb : Nat)
    (hloop : M loop = loopCtr .c0 dsp cont)
    (hskip : ∀ (a : α) (x x' o : List Bool) (s rem i : Nat), x.length ≤ L → rem ≤ L →
      spec x = some (a, x') →
      ∃ (j : Nat) (c : List Bool), j ≤ sb ∧ x = c ++ x' ∧ RunsTo M j
        (cfg .start dsp x o (loc i (s + (keys a).length) 0 rem 0))
        (cfg .start loop x' (c.reverse ++ o) (loc i s 0 rem 0)))
    (htee : ∀ (a : α) (x x' o : List Bool) (s rem i : Nat) (k : Nat ⊕ Nat), x.length ≤ L →
      rem ≤ L → spec x = some (a, x') → (keys a)[s]? = some k →
      ∃ (j : Nat) (c inp : List Bool), j ≤ tb ∧ x = c ++ inp ∧ RunsTo M j
        (cfg .start dsp x o (loc i s 0 rem 0))
        (cfg .start park inp (c.reverse ++ o) (locT i 0 0 0 (idxOf k) (tagOf k))))
    (as : List α) (x y o : List Bool) (s i : Nat) (k : Nat ⊕ Nat) (hxL : x.length ≤ L)
    (has : as.length ≤ L) (hc : decCountB spec as.length x = some (as, y))
    (hk : (as.flatMap keys)[s]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ as.length * (sb + 1) + (tb + 1) ∧ x = c ++ inp ∧
      RunsTo M j (cfg .start loop x o (loc i s 0 as.length 0))
        (cfg .start park inp (c.reverse ++ o) (locT i 0 0 0 (idxOf k) (tagOf k))) :=
  Proofs.Computability.Pds.Table.locate_gen loop dsp park cont keys spec L sb tb hloop hskip
    htee as x y o s i k hxL has hc hk

/-! ## The operation, with table selection -/

/-- **The table scan, as an operation.** The table is located by a **prelude** — a run that
reads whatever fields come before it — and its items by an `ItemOk` reader, so the same
operation scans the declared states (no prelude, serialized states) and the alphabet (the
states field first, bare numbers). -/
theorem table_scan_gen {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {base : Ctr → List Unit}
    {α : Type} {enc : α → List Bool} {cost : α → Nat} {ix tg : α → Nat} (site : TblGenSite Λ)
    (hs : TblGenOk M site enc cost ix tg) (k : Nat ⊕ Nat) (as : List α)
    (bs pre mid r1 inp o : List Bool) (p fl : Nat) (hbs : bs = pre ++ mid)
    (hmid : mid = encNum as.length ++ (as.flatMap enc ++ r1))
    (hsplit : o.reverse ++ inp = bs)
    (hpre : RunsTo M p (cfg .start site.pre bs [] (wkey base k fl 0))
      (cfg .start site.tl1 mid pre.reverse (wkey base k fl 0))) :
    ∃ (j : Nat),
      j ≤ 3 * bs.length + 2 * as.length + 5 + p + scanBoundG (idxOf k) (as.map ix) ∧
      RunsTo M j (cfg .start site.park inp o (wkey base k fl 0))
        (cfg .start site.cont [] bs.reverse
          (wkey base k (fl + countHits (idxOf k) (tagOf k) ix tg as) 0)) :=
  Proofs.Computability.Pds.Table.table_scan_gen site hs k as bs pre mid r1 inp o p fl hbs hmid
    hsplit hpre

/-! ## The conjunct, at the source level -/

/-- The conjunct on the tuple is the conjunct on the query it denotes. -/
theorem tupleScoped_eq (t : QueryTuple) : tupleScoped t = rulesScoped (toQuery t) :=
  Proofs.Computability.Pds.Table.tupleScoped_eq t

/-- **The machine's language, in source terms.** -/
theorem tabLang_iff (bs : List Bool) :
    tabLang bs = true ↔
      ∃ t : QueryTuple, specQuery bs = some (t, []) ∧ rulesScoped (toQuery t) = true :=
  Proofs.Computability.Pds.Table.tabLang_iff bs

/-- **On coded token strings it is a condition on the decoded query**: the string decodes, and
every rule of the query it decodes to has a declared source. -/
theorem tabLang_tokensBits (ts : List Tok) :
    tabLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ rulesScoped q = true :=
  Proofs.Computability.Pds.Table.tabLang_tokensBits ts

/-- **Every valid query satisfies the conjunct**: it is the first factor of
`Checker.ruleOk`. -/
theorem rulesScoped_of_valid {q : Query} (h : Checker.valid q = true) : rulesScoped q = true :=
  Proofs.Computability.Pds.Table.rulesScoped_of_valid h

/-- **And so does every well-formed query**: it is the first factor of
`Encode.Query.wellFormed`'s rules clause. -/
theorem rulesScoped_of_wellFormed {q : Query} (h : Query.wellFormed q = true) :
    rulesScoped q = true :=
  Proofs.Computability.Pds.Table.rulesScoped_of_wellFormed h

end Silmaril.Computability.Pds.Table
