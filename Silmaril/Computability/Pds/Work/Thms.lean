module

public import Silmaril.Computability.Pds.Work.Defs
import Silmaril.Proofs.Computability.Pds.Work

public section

namespace Silmaril.Computability.Pds.Work

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Turing

/-! ## The work-stack machinery

Each operation, for an arbitrary machine over the grammar's stacks, with an **exact transition
count** and a **frame**: the stacks named in the statement are the only ones that change. -/

section Machinery

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

/-- **Copying a tally**: `n` ticks move onto another counter in exactly `n + 1` transitions,
the source is emptied, nothing else changes. -/
theorem copy_run {L cont : Λ} {src dst : Ctr} (hL : M L = copyStmt src dst L cont)
    (hne : dst ≠ src) (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit)
    (h : cs src = List.replicate n ()) :
    RunsTo M (n + 1) (cfg s L bs o cs)
      (cfg .start cont bs o
        (Function.update (Function.update cs src []) dst (List.replicate n () ++ cs dst))) :=
  Proofs.Computability.Pds.Work.copy_run hL hne n s bs o cs h

/-- **Duplicating a tally**: `n` ticks become `n` on each of two counters, in exactly `n + 1`
transitions — this is how a key survives being compared. -/
theorem dup_run {L cont : Λ} {src d₁ d₂ : Ctr} (hL : M L = dupStmt src d₁ d₂ L cont)
    (h1 : d₁ ≠ src) (h2 : d₂ ≠ src) (h12 : d₂ ≠ d₁) (n : Nat) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (h : cs src = List.replicate n ()) :
    RunsTo M (n + 1) (cfg s L bs o cs)
      (cfg .start cont bs o
        (Function.update (Function.update (Function.update cs src []) d₁
          (List.replicate n () ++ cs d₁)) d₂ (List.replicate n () ++ cs d₂))) :=
  Proofs.Computability.Pds.Work.dup_run hL h1 h2 h12 n s bs o cs h

/-- **Clearing a counter**: exactly `n + 1` transitions. -/
theorem clear_run {L cont : Λ} {d : Ctr} (hL : M L = clearStmt d L cont) (n : Nat) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) (h : cs d = List.replicate n ()) :
    RunsTo M (n + 1) (cfg s L bs o cs)
      (cfg .start cont bs o (Function.update cs d [])) :=
  Proofs.Computability.Pds.Work.clear_run hL n s bs o cs h

/-- **Equal tallies compare equal**: both counters are consumed in exactly `n + 1`
transitions and the machine takes the `eqL` branch. -/
theorem eq_run_eq {L eqL neqL : Λ} {a b : Ctr} (hL : M L = eqStmt a b L eqL neqL)
    (hab : b ≠ a) (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit)
    (ha : cs a = List.replicate n ()) (hb : cs b = List.replicate n ()) :
    RunsTo M (n + 1) (cfg s L bs o cs)
      (cfg .start eqL bs o (Function.update (Function.update cs a []) b [])) :=
  Proofs.Computability.Pds.Work.eq_run_eq hL hab n s bs o cs ha hb

/-- **Unequal tallies compare unequal**: the machine takes the `neqL` branch within
`min + 1` transitions, leaving both counters no higher than they started. -/
theorem eq_run_ne {L eqL neqL : Λ} {a b : Ctr} (hL : M L = eqStmt a b L eqL neqL)
    (hab : b ≠ a) (na nb : Nat) (hne : na ≠ nb) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (ha : cs a = List.replicate na ())
    (hb : cs b = List.replicate nb ()) :
    ∃ (j : Nat) (ya yb : List Unit), j ≤ min na nb + 1 ∧ ya.length ≤ na ∧ yb.length ≤ nb ∧
      RunsTo M j (cfg s L bs o cs)
        (cfg .start neqL bs o (Function.update (Function.update cs a ya) b yb)) :=
  Proofs.Computability.Pds.Work.eq_run_ne hL hab na nb hne s bs o cs ha hb

/-- **Restoring the input**: the echoed output moves back onto the input stack in its original
order, in exactly `|out| + 1` transitions, counters untouched. -/
theorem restore_run {L cont : Λ} (hL : M L = restoreStmt L cont) (o : List Bool) (s : St)
    (bs : List Bool) (cs : Ctr → List Unit) :
    RunsTo M (o.length + 1) (cfg s L bs o cs) (cfg .start cont (o.reverse ++ bs) [] cs) :=
  Proofs.Computability.Pds.Work.restore_run hL o s bs cs

/-- **Reading a serialized state into tallies**: exactly `2 * index + 4` transitions — one per
bit — leaving the index on one counter and the tag on another, the consumed bits reversed on
the output stack and the suffix unread. This is what makes a serialized index comparable. -/
theorem stateTally_run {T1 T2 N1 N2 cont : Λ} {dTag dNum : Ctr}
    (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecondTally dTag N1 N1)
    (h3 : M N1 = pairFirst N2) (h4 : M N2 = numSecondCtr dNum N1 cont) (hne : dNum ≠ dTag)
    (x : Nat ⊕ Nat) (bs o : List Bool) (cs : Ctr → List Unit) :
    RunsTo M (2 * idxOf x + 4) (cfg .start T1 (encStateB x ++ bs) o cs)
      (cfg .start cont bs ((encStateB x).reverse ++ o)
        (Function.update (Function.update cs dTag (List.replicate (tagOf x) () ++ cs dTag))
          dNum (List.replicate (idxOf x) () ++ cs dNum))) :=
  Proofs.Computability.Pds.Work.stateTally_run h1 h2 h3 h4 hne x bs o cs

/-- **A malformed serialized state rejects**, within `|bits| + 4` transitions. -/
theorem stateTally_fail {T1 T2 N1 N2 cont : Λ} {dTag dNum : Ctr}
    (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecondTally dTag N1 N1)
    (h3 : M N1 = pairFirst N2) (h4 : M N2 = numSecondCtr dNum N1 cont) (bs : List Bool)
    (h : specState bs = none) (o : List Bool) (cs : Ctr → List Unit) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit), j ≤ bs.length + 4 ∧
      RunsTo M j (cfg .start T1 bs o cs) (hlt .reject bs' o' cs') :=
  Proofs.Computability.Pds.Work.stateTally_fail h1 h2 h3 h4 bs h o cs

/-! ## The scan, generic in the item reader

The loop body is proved once against `CmpOk`; reading one item is a hypothesis (`ItemOk`), so
the same scan serves a table of serialized states and a table of bare unary numbers — which is
the **table selection** a validator needs. -/

/-- **One item, for any table**: the loop dispatches, the item is read into `item`/`itemTag`,
compared against the key, a match is recorded, and the work stacks are cleared. -/
theorem item_run_gen {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {base : Ctr → List Unit}
    {α : Type} {enc : α → List Bool} {cost : α → Nat} {ix tg : α → Nat} (cp : CmpSite Λ)
    (hc : CmpOk M cp) (hitem : ItemOk M cp.entry cp.dupK enc cost ix tg) (k : Nat ⊕ Nat)
    (x : α) (bs o : List Bool) (fl rem : Nat) :
    ∃ (j : Nat), j ≤ itemBoundG (idxOf k) (ix x) ∧
      RunsTo M j
        (cfg .start cp.sloop (enc x ++ bs) o (wkey base k fl (rem + 1)))
        (cfg .start cp.sloop bs ((enc x).reverse ++ o)
          (wkey base k (if ix x = idxOf k ∧ tg x = tagOf k then fl + 1 else fl) rem)) :=
  Proofs.Computability.Pds.Work.item_run_gen cp hc hitem k x bs o fl rem

/-- **The scan, for any table**: one pass, the key preserved across every comparison, the flag
counting the items whose index **and** tag are the key's. -/
theorem scan_run_gen {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {base : Ctr → List Unit}
    {α : Type} {enc : α → List Bool} {cost : α → Nat} {ix tg : α → Nat} (cp : CmpSite Λ)
    (hc : CmpOk M cp) (hitem : ItemOk M cp.entry cp.dupK enc cost ix tg) (k : Nat ⊕ Nat)
    (as : List α) (bs o : List Bool) (fl : Nat) :
    ∃ (j : Nat), j ≤ scanBoundG (idxOf k) (as.map ix) ∧
      RunsTo M j
        (cfg .start cp.sloop (as.flatMap enc ++ bs) o (wkey base k fl as.length))
        (cfg .start cp.fin bs ((as.flatMap enc).reverse ++ o)
          (wkey base k (fl + countHits (idxOf k) (tagOf k) ix tg as) 0)) :=
  Proofs.Computability.Pds.Work.scan_run_gen cp hc hitem k as bs o fl

/-- A machine implementing the state-table scan implements the pipeline. -/
theorem cmpOk_of {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} (site : ScanSite Λ)
    (hs : ScanOk M site) : CmpOk M (cmpOf site) :=
  Proofs.Computability.Pds.Work.cmpOk_of site hs

/-- **A serialized state is a table item**, for any machine carrying the four clauses that
read one. -/
theorem itemOk_stateAt {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {T1 T2 N1 N2 cont : Λ}
    (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecondTally .itemTag N1 N1)
    (h3 : M N1 = pairFirst N2) (h4 : M N2 = numSecondCtr .item N1 cont) :
    ItemOk M T1 cont encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf :=
  Proofs.Computability.Pds.Work.itemOk_stateAt h1 h2 h3 h4

/-- **A serialized state is a table item.** -/
theorem itemOk_state {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} (site : ScanSite Λ)
    (hs : ScanOk M site) :
    ItemOk M (cmpOf site).entry (cmpOf site).dupK encStateB (fun x => 2 * idxOf x + 4) idxOf
      tagOf :=
  Proofs.Computability.Pds.Work.itemOk_state site hs

/-- **A bare unary number is a table item** — the alphabet table's reader, with the tag left
at zero, so `Sum.inl n` is the key that matches it. -/
theorem itemOk_num {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {L1 L2 cont : Λ}
    (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecondCtr .item L1 cont) :
    ItemOk M L1 cont encNum (fun n => 2 * n + 2) id (fun _ => 0) :=
  Proofs.Computability.Pds.Work.itemOk_num h1 h2

/-- At most one hit per table item. -/
theorem countHits_le {α : Type} (ki kt : Nat) (ix tg : α → Nat) (as : List α) :
    countHits ki kt ix tg as ≤ as.length :=
  Proofs.Computability.Pds.Work.countHits_le ki kt ix tg as

/-- A number table's hits are positive exactly when the key's index occurs in it. -/
theorem countHits_num_pos (n : Nat) (ls : List Nat) :
    0 < countHits n 0 id (fun _ => 0) ls ↔ n ∈ ls :=
  Proofs.Computability.Pds.Work.countHits_num_pos n ls

/-- **A scan's bound**, from the table items' indices: one pass per item. -/
theorem scanBoundG_le (kk L : Nat) (hk : kk ≤ L) (is : List Nat) (h : ∀ i ∈ is, i ≤ L) :
    scanBoundG kk is ≤ (is.length + 1) * (10 * L + 44) :=
  Proofs.Computability.Pds.Work.scanBoundG_le kk L hk is h

/-- A state table's hits are the key's matches. -/
theorem countHits_state (k : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat)) :
    countHits (idxOf k) (tagOf k) idxOf tagOf ss = countMatches k ss :=
  Proofs.Computability.Pds.Work.countHits_state k ss

/-- And its generic bound is `scanBound`. -/
theorem scanBoundG_state (kk : Nat) (ss : List (Nat ⊕ Nat)) :
    scanBoundG kk (ss.map idxOf) = scanBound kk ss :=
  Proofs.Computability.Pds.Work.scanBoundG_state kk ss

end Machinery

/-! ## The validator's stages -/

/-- The key stage: a tagged index read into the key stacks. -/
theorem key_run (k : Nat ⊕ Nat) (bs o : List Bool) :
    RunsTo scopeProgram (2 * idxOf k + 4)
      (cfg .start WLbl.kt1 (encStateB k ++ bs) o noCtr)
      (cfg .start WLbl.sl1 bs ((encStateB k).reverse ++ o) (wkey noCtr k 0 0)) :=
  Proofs.Computability.Pds.Work.key_run k bs o

/-- The length prefix stage: the loop counter is loaded. -/
theorem prefix_run (k : Nat ⊕ Nat) (n : Nat) (bs o : List Bool) :
    RunsTo scopeProgram (2 * n + 2)
      (cfg .start WLbl.sl1 (encNum n ++ bs) o (wkey noCtr k 0 0))
      (cfg .start WLbl.sloop bs ((encNum n).reverse ++ o) (wkey noCtr k 0 n)) :=
  Proofs.Computability.Pds.Work.prefix_run k n bs o

/-- **One item of the scan**: the item is tallied and compared against the key — index and
tag — a match is recorded, the work stacks are cleared, and the loop resumes with the key
intact. The flag grows **exactly when the item is the key**. -/
theorem item_run (k x : Nat ⊕ Nat) (bs o : List Bool) (fl rem : Nat) :
    ∃ (j : Nat), j ≤ itemBound (idxOf k) x ∧
      RunsTo scopeProgram j
        (cfg .start WLbl.sloop (encStateB x ++ bs) o (wkey noCtr k fl (rem + 1)))
        (cfg .start WLbl.sloop bs ((encStateB x).reverse ++ o)
          (wkey noCtr k (if x = k then fl + 1 else fl) rem)) :=
  Proofs.Computability.Pds.Work.item_run k x bs o fl rem

/-- **The membership scan**: one pass over the list, the key preserved across every
comparison, the flag counting the matches — in at most `scanBound` transitions. -/
theorem scan_run (k : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat)) (bs o : List Bool) (fl : Nat) :
    ∃ (j : Nat), j ≤ scanBound (idxOf k) ss ∧
      RunsTo scopeProgram j
        (cfg .start WLbl.sloop (elemsBitsOf ss ++ bs) o (wkey noCtr k fl ss.length))
        (cfg .start WLbl.fin bs ((elemsBitsOf ss).reverse ++ o)
          (wkey noCtr k (fl + countMatches k ss) 0)) :=
  Proofs.Computability.Pds.Work.scan_run k ss bs o fl

/-- **A failing item rejects**: the scan runs the well-formed items and the failing one halts
in `reject`. -/
theorem scan_fail (k : Nat ⊕ Nat) (L : Nat) (hk : idxOf k ≤ L) (n : Nat) (bs : List Bool)
    (hlen : bs.length ≤ L) (h : decCountB specState n bs = none) (o : List Bool) (fl : Nat) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit),
      j ≤ (n + 1) * (10 * L + 44) ∧
        RunsTo scopeProgram j (cfg .start WLbl.sloop bs o (wkey noCtr k fl n))
          (hlt .reject bs' o' cs') :=
  Proofs.Computability.Pds.Work.scan_fail k L hk n bs hlen h o fl

/-- The verdict: the input must be exhausted, and then the flag decides. -/
theorem verdict_run (k : Nat ⊕ Nat) (f : Nat) (o : List Bool) :
    ∃ (c : TM2.Cfg alph WLbl St), RunsTo scopeProgram 2
        (cfg .start WLbl.fin [] o (wkey noCtr k f 0)) c ∧ Halted scopeProgram c ∧
      (accepts c = true ↔ 0 < f) :=
  Proofs.Computability.Pds.Work.verdict_run k f o

theorem countMatches_pos_iff (k : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat)) :
    0 < countMatches k ss ↔ k ∈ ss :=
  Proofs.Computability.Pds.Work.countMatches_pos_iff k ss

/-! ## The decision -/

/-- **The validator decides the root-scope conjunct, on every bit string.** It halts within
`scopeBound |bits|` transitions — quadratic in the input length — and accepts **iff** the bits
are a complete encoding of a tagged index together with a list containing it.

The two rejections are different events: a **malformed** encoding fails inside a field
(`stateTally_fail`, `scan_fail`, or the length prefix), while a **well-formed but
out-of-scope** input runs the whole scan and fails at the verdict. -/
theorem scopeReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph WLbl St), j ≤ scopeBound bs.length ∧
      runSteps scopeProgram j (cfg .start WLbl.kt1 bs [] noCtr) = some c ∧
      Halted scopeProgram c ∧ (accepts c = true ↔ scopeOk bs = true) :=
  Proofs.Computability.Pds.Work.scopeReader_decides bs

/-- Parsing determines the input, for the validator's shape. -/
theorem specScope_sound {bs : List Bool} {k : Nat ⊕ Nat} {ss : List (Nat ⊕ Nat)}
    {rest : List Bool} (h : specScope bs = some ((k, ss), rest)) :
    bs = encStateB k ++ (encNum ss.length ++ (elemsBitsOf ss ++ rest)) :=
  Proofs.Computability.Pds.Work.specScope_sound h

/-! ## Linking the decoder to a second traversal

`restoreStmt` at [the query decoder's](../Grammar/Defs.lean) finish label is a real machine
continuation: the encoding the decoder echoed comes back onto the input stack in its original
order, with every counter empty, so a validating traversal starts from the configuration it
needs. -/

/-- **The decoder's continuation.** Any machine that reads the query and runs `restoreStmt` at
the finish label reaches `cont` with the input restored, the output stack empty and every
counter empty, in `costQueryB t + |bits| + 1` transitions. -/
theorem query_restore {M : Grammar.QLbl → TM2.Stmt alph Grammar.QLbl St}
    {cont : Grammar.QLbl} (hM : Grammar.ReadsQuery M)
    (hdone : M Grammar.QLbl.done = restoreStmt Grammar.QLbl.done cont) {bs : List Bool}
    {t : Grammar.QueryTuple} (h : Grammar.specQuery bs = some (t, [])) :
    RunsTo M (Grammar.costQueryB t + (bs.length + 1))
      (cfg .start (Grammar.QLbl.lst Grammar.ListSite.states Grammar.LPos.l1) bs [] noCtr)
      (cfg .start cont bs [] noCtr) :=
  Proofs.Computability.Pds.Work.query_restore hM hdone h

end Silmaril.Computability.Pds.Work
