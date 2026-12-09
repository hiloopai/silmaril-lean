module

public import Silmaril.Computability.Pds.Table.Defs
public import Silmaril.Proofs.Computability.Pds.Integrate

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Table

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Proofs.Computability.Pds.Grammar (upd_inp upd_ctr ctr_eq_self numCtr_run)
open Turing

/-! ## The machine reads the query

Only the finish and the reserved `val` labels differ from `queryProgram`, so the decoder —
including the site-indexed copy of the first three fields a round re-runs — is inherited. -/

theorem readsQuery_tab : ReadsQuery tabProgram := by
  intro l hl
  cases l with
  | num i p => rfl
  | tag i p => rfl
  | lst i p => rfl
  | done => simp [ctrlLbl] at hl
  | val v => simp [ctrlLbl] at hl
  | sw s v => simp [ctrlLbl] at hl

/-! ## The round traversal's fields are valid -/

theorem fRState_valid : Valid tabProgram fRState :=
  fStateAt_valid readsQuery_tab .rst .rsn rfl

theorem fRStates_valid : Valid tabProgram fRStates :=
  fListAt_valid readsQuery_tab .rstates _ fRState_valid rfl rfl (by decide)

theorem fRLetters_valid : Valid tabProgram fRLetters :=
  fListAt_valid readsQuery_tab .rletters _ (fNumAt_valid readsQuery_tab .rle) rfl rfl
    (by decide)

theorem fRTarget_valid : Valid tabProgram fRTarget :=
  prodF_valid (fNumAt .rlc) (fNumAt_valid readsQuery_tab .rlc) _
    (fListAt_valid readsQuery_tab .rpush _ (fNumAt_valid readsQuery_tab .rpu) rfl rfl
      (by decide)) rfl

theorem fRTargets_valid : Valid tabProgram fRTargets :=
  fListAt_valid readsQuery_tab .rtargets _ fRTarget_valid rfl rfl (by decide)

/-- **A skipped rule is read by the compiled rule field**, whose exit is the subject list's
loop — so skipping an item costs the loop step, the dispatch step and the field. -/
theorem fRRule_valid : Valid tabProgram fRRule :=
  prodF_valid (fNumAt .rrs) (fNumAt_valid readsQuery_tab .rrs) _
    (prodF_valid (fNumAt .rrp) (fNumAt_valid readsQuery_tab .rrp) _ fRTargets_valid rfl) rfl

/-- The round's rule field reads exactly what the decoder's does. -/
theorem fRRule_spec : fRRule.spec = fQRule.spec := rfl

/-- And encodes exactly what the decoder's does. -/
theorem fRRule_enc : fRRule.enc = fQRule.enc := rfl

/-- The round's states field reads exactly what the decoder's does. -/
theorem fRStates_spec : fRStates.spec = fQStates.spec := rfl

/-- The round's letters field reads exactly what the decoder's does. -/
theorem fRLetters_spec : fRLetters.spec = fQLetters.spec := rfl

/-! ## The sites -/

theorem tabScan_ok : ScanOk tabProgram tabScan where
  hloop := rfl
  hit1 := rfl
  hit2 := rfl
  hin1 := rfl
  hin2 := rfl
  hdupK := rfl
  hdupKT := rfl
  hrstK := rfl
  hrstKT := rfl
  heqI := rfl
  heqT := rfl
  hsetF := rfl
  hclrI := rfl
  hclrA := rfl
  hclrIT := rfl
  hclrAT := rfl

theorem tabSite_ok : TblOk tabProgram tabSite where
  hpark := rfl
  hrst2 := rfl
  htl1 := rfl
  htl2 := rfl
  hscan := tabScan_ok
  hfin := rfl

/-! ## The two new statements, one transition each -/

section Steps

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

theorem step_push (L cont : Λ) {d : Ctr} (hL : M L = pushStmt d cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg s cont bs o (Function.update cs d (() :: cs d))) := by
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, pushStmt]
  show some (TM2.Cfg.mk (some cont) s
      (Function.update (stks bs o cs) (Stk.ctr d) (() :: cs d))) = _
  rw [upd_ctr]
  rfl

theorem step_flagContOn_cons (L cont : Λ) {d : Ctr} (hL : M L = flagContOn d cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) (u : List Unit) (h : cs d = () :: u) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start cont bs o (Function.update cs d u)) := by
  have hcs : stks bs o cs (Stk.ctr d) = () :: u := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, flagContOn]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_flagContOn_nil (L cont : Λ) {d : Ctr} (hL : M L = flagContOn d cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) (h : cs d = []) :
    TM2.step M (cfg s L bs o cs) = some (hlt .reject bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr d) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, flagContOn]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil]
  rw [upd_ctr, ctr_eq_self cs d h]
  rfl

theorem step_flagCont_cons (L cont : Λ) (hL : M L = flagContStmt cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) (u : List Unit) (h : cs .flag = () :: u) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start cont bs o (Function.update cs .flag u)) :=
  step_flagContOn_cons L cont hL s bs o cs u h

theorem step_flagCont_nil (L cont : Λ) (hL : M L = flagContStmt cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) (h : cs .flag = []) :
    TM2.step M (cfg s L bs o cs) = some (hlt .reject bs o cs) :=
  step_flagContOn_nil L cont hL s bs o cs h

/-- **An empty counter continues**; a nonempty one rejects. `flagContOn`'s mirror: on a
countdown it says the countdown came out **exactly** even, and on a key's tag that the key is a
control root. -/
theorem step_emptyContOn_nil (L cont : Λ) {d : Ctr} (hL : M L = emptyContOn d cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) (h : cs d = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start cont bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr d) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, emptyContOn]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil]
  rw [upd_ctr, ctr_eq_self cs d h]
  rfl

theorem step_emptyContOn_cons (L cont : Λ) {d : Ctr} (hL : M L = emptyContOn d cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) (u : List Unit) (h : cs d = () :: u) :
    TM2.step M (cfg s L bs o cs) = some (hlt .reject bs o (Function.update cs d u)) := by
  have hcs : stks bs o cs (Stk.ctr d) = () :: u := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, emptyContOn]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_accept (L : Λ) (hL : M L = acceptStmt) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs o cs) = some (hlt .accept bs o cs) := by
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, acceptStmt]
  rfl

end Steps

/-! ## The operation: a bounded table scan, callable from a field loop

From anywhere in a traversal, with the key tallied, the machine parks the rest of the
encoding, restores it, scans the declared-states table and returns to the continuation with
the key preserved, the encoding intact and every other counter untouched. -/

section Operation

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {base : Ctr → List Unit}

/-- **The table scan, as an operation.** The table is located by a **prelude** — a run that
reads whatever fields come before it — and its items by an `ItemOk` reader, so the same
operation scans the declared states (no prelude, serialized states) and the alphabet (the
states field first, bare numbers). `hsplit` says only that the traversal's cursor is somewhere
in the encoding. -/
theorem table_scan_gen {α : Type} {enc : α → List Bool} {cost : α → Nat} {ix tg : α → Nat}
    (site : TblGenSite Λ) (hs : TblGenOk M site enc cost ix tg) (k : Nat ⊕ Nat) (as : List α)
    (bs pre mid r1 inp o : List Bool) (p fl : Nat) (hbs : bs = pre ++ mid)
    (hmid : mid = encNum as.length ++ (as.flatMap enc ++ r1))
    (hsplit : o.reverse ++ inp = bs)
    (hpre : RunsTo M p (cfg .start site.pre bs [] (wkey base k fl 0))
      (cfg .start site.tl1 mid pre.reverse (wkey base k fl 0))) :
    ∃ (j : Nat),
      j ≤ 3 * bs.length + 2 * as.length + 5 + p + scanBoundG (idxOf k) (as.map ix) ∧
      RunsTo M j (cfg .start site.park inp o (wkey base k fl 0))
        (cfg .start site.cont [] bs.reverse
          (wkey base k (fl + countHits (idxOf k) (tagOf k) ix tg as) 0)) := by
  -- park what is left of the input
  have hpark := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := M) hs.hpark inp .start o
    (wkey base k fl 0)
  -- restore the whole encoding
  have hrev : (inp.reverse ++ o).reverse = bs := by
    rw [List.reverse_append, List.reverse_reverse, hsplit]
  have hrst : RunsTo M ((inp.reverse ++ o).length + 1)
      (cfg .start site.rst2 [] (inp.reverse ++ o) (wkey base k fl 0))
      (cfg .start site.pre bs [] (wkey base k fl 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := M) hs.hrst2
      (inp.reverse ++ o) .start [] (wkey base k fl 0)
    rw [List.append_nil, hrev] at h
    exact h
  -- the table's length prefix
  have hpref : RunsTo M (2 * as.length + 2)
      (cfg .start site.tl1 mid pre.reverse (wkey base k fl 0))
      (cfg .start site.cmp.sloop (as.flatMap enc ++ r1)
        ((encNum as.length).reverse ++ pre.reverse) (wkey base k fl as.length)) := by
    rw [hmid, Silmaril.Proofs.Computability.Pds.Work.wkey_eq,
      Silmaril.Proofs.Computability.Pds.Work.wkey_eq]
    have h := numCtr_run (M := M) (L1 := site.tl1) (L2 := site.tl2)
      (cont := site.cmp.sloop) (d := Ctr.c0) hs.htl1 hs.htl2 as.length
      (as.flatMap enc ++ r1) pre.reverse (wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl 0)
    have hc : (wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl 0) Ctr.c0 = ([] : List Unit) := rfl
    rw [hc, show List.replicate as.length () ++ ([] : List Unit)
      = List.replicate as.length () from List.append_nil _,
      Silmaril.Proofs.Computability.Pds.Work.wst_c0] at h
    exact h
  -- the scan
  obtain ⟨j3, hj3, hscan⟩ := Silmaril.Proofs.Computability.Pds.Work.scan_run_gen (base := base)
    site.cmp hs.hcmp hs.hitem k as r1 ((encNum as.length).reverse ++ pre.reverse) fl
  -- park what the scan left unread
  have hfin : RunsTo M (r1.length + 1)
      (cfg .start site.cmp.fin r1
        ((as.flatMap enc).reverse ++ ((encNum as.length).reverse ++ pre.reverse))
        (wkey base k (fl + countHits (idxOf k) (tagOf k) ix tg as) 0))
      (cfg .start site.cont [] bs.reverse
        (wkey base k (fl + countHits (idxOf k) (tagOf k) ix tg as) 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := M) hs.hfin r1 .start
      ((as.flatMap enc).reverse ++ ((encNum as.length).reverse ++ pre.reverse))
      (wkey base k (fl + countHits (idxOf k) (tagOf k) ix tg as) 0)
    have hout : r1.reverse ++ ((as.flatMap enc).reverse ++
        ((encNum as.length).reverse ++ pre.reverse)) = bs.reverse := by
      rw [hbs, hmid]
      simp only [List.reverse_append, List.append_assoc]
    rw [hout] at h
    exact h
  refine ⟨inp.length + 1 + ((inp.reverse ++ o).length + 1) + p + (2 * as.length + 2) + j3 +
    (r1.length + 1), ?_, ?_⟩
  · have h1 : inp.length ≤ bs.length := by
      rw [← hsplit, List.length_append]
      omega
    have h2 : (inp.reverse ++ o).length = bs.length := by
      rw [← hsplit]
      simp only [List.length_append, List.length_reverse]
      omega
    have h3 : r1.length ≤ bs.length := by
      rw [hbs, hmid]
      simp only [List.length_append]
      omega
    omega
  · exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hpark hrst)
      hpre) hpref) hscan) hfin

/-- **The states-table scan**, as #7501 stated it: the table is the encoding's first field and
its items are serialized states, so there is no prelude. -/
theorem table_scan_run (site : TblSite Λ) (hs : TblOk M site) (k : Nat ⊕ Nat)
    (ss : List (Nat ⊕ Nat)) (bs r1 inp o : List Bool)
    (hdec : bs = encNum ss.length ++ (elemsBitsOf ss ++ r1))
    (hsplit : o.reverse ++ inp = bs) (fl : Nat) :
    ∃ (j : Nat), j ≤ 5 * bs.length + 5 + scanBound (idxOf k) ss ∧
      RunsTo M j (cfg .start site.park inp o (wkey base k fl 0))
        (cfg .start site.cont [] bs.reverse (wkey base k (fl + countMatches k ss) 0)) := by
  have hgen : TblGenOk M (genOf site) encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf :=
    { hpark := hs.hpark, hrst2 := hs.hrst2, htl1 := hs.htl1, htl2 := hs.htl2,
      hcmp := Silmaril.Proofs.Computability.Pds.Work.cmpOk_of site.scan hs.hscan,
      hitem := Silmaril.Proofs.Computability.Pds.Work.itemOk_state site.scan hs.hscan,
      hfin := hs.hfin }
  obtain ⟨j, hj, hrun⟩ := table_scan_gen (base := base) (genOf site) hgen k ss bs [] bs r1 inp o
    0 fl (by rw [List.nil_append]) hdec hsplit (by
      rw [List.reverse_nil]
      exact RunsTo.refl M _)
  rw [Silmaril.Proofs.Computability.Pds.Work.scanBoundG_state] at hj
  rw [Silmaril.Proofs.Computability.Pds.Work.countHits_state] at hrun
  have hsl : ss.length ≤ bs.length := by
    have h1 := Silmaril.Proofs.Computability.Pds.Work.length_le_elemsBits ss
    rw [hdec]
    simp only [List.length_append]
    omega
  exact ⟨j, by omega, hrun⟩

end Operation

/-! ## Passes compose -/

section Passes

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

/-- A pass's bound is an upper bound: it may be weakened to a common one. -/
theorem Pass.mono {bs : List Bool} {e1 e2 : Λ} {B B' : Nat} {P : Bool}
    (h : Pass M bs e1 e2 B P) (hB : B ≤ B') : Pass M bs e1 e2 B' P := by
  obtain ⟨j, c, hj, hr, hok, hbad⟩ := h
  exact ⟨j, c, by omega, hr, hok, hbad⟩

/-- **Two passes in sequence decide their conjunction.** The first hands the second exactly
the configuration it was given, so nothing but the bounds has to be re-proved. -/
theorem Pass.seq {bs : List Bool} {e1 e2 e3 : Λ} {B1 B2 : Nat} {P Q : Bool}
    (h1 : Pass M bs e1 e2 B1 P) (h2 : Pass M bs e2 e3 B2 Q) :
    Pass M bs e1 e3 (B1 + B2) (P && Q) := by
  obtain ⟨j1, c1, hj1, hr1, hok1, hbad1⟩ := h1
  cases hP : P with
  | false =>
    refine ⟨j1, c1, by omega, hr1, ?_, fun _ => hbad1 hP⟩
    intro hPQ
    simp at hPQ
  | true =>
    obtain ⟨j2, c2, hj2, hr2, hok2, hbad2⟩ := h2
    have hc1 : RunsTo M j1 (cfg .start e1 bs [] (loc 0 0 0 0 0))
        (cfg .start e2 bs [] (loc 0 0 0 0 0)) := by
      have := hok1 hP
      rw [← this]
      exact hr1
    refine ⟨j1 + j2, c2, by omega, RunsTo.trans hc1 hr2, ?_, ?_⟩
    · intro hPQ
      exact hok2 (by simpa using hPQ)
    · intro hPQ
      exact hbad2 (by simpa using hPQ)

/-- **A pass that accepts at the end decides its condition**, and on acceptance the encoding
is intact on the input stack with every counter clear. -/
theorem Pass.decides {bs : List Bool} {e1 eacc : Λ} {B : Nat} {P : Bool}
    (h : Pass M bs e1 eacc B P) (hacc : M eacc = acceptStmt) :
    ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ B + 1 ∧
      runSteps M j (cfg .start e1 bs [] (loc 0 0 0 0 0)) = some c ∧ Halted M c ∧
      (accepts c = true ↔ P = true) ∧
      (accepts c = true → c = hlt .accept bs [] (loc 0 0 0 0 0)) := by
  obtain ⟨j, c, hj, hr, hok, hbad⟩ := h
  cases hP : P with
  | true =>
    have hc : RunsTo M j (cfg .start e1 bs [] (loc 0 0 0 0 0))
        (cfg .start eacc bs [] (loc 0 0 0 0 0)) := by
      have := hok hP
      rw [← this]
      exact hr
    refine ⟨j + 1, hlt .accept bs [] (loc 0 0 0 0 0), by omega,
      RunsTo.trans hc (RunsTo.one (step_accept (M := M) eacc hacc .start bs []
        (loc 0 0 0 0 0))),
      Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_, fun _ => rfl⟩
    rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]
    simp
  | false =>
    obtain ⟨hh, ha⟩ := hbad hP
    refine ⟨j, c, by omega, hr, hh, ?_, fun hx => absurd hx (by rw [ha]; simp)⟩
    rw [ha]

end Passes

/-! ## The round's counter bookkeeping

Six update lemmas, and the two identities that let a round hand its configuration to the scan
and get it back. -/

theorem loc_c0 (ix sk bk rem key m : Nat) :
    Function.update (loc ix sk bk rem key) .c0 (List.replicate m ()) = loc ix sk bk m key := by
  funext d; cases d <;> simp [loc, locT, wst, rsts, rstsI]

theorem loc_key (ix sk bk rem key m : Nat) :
    Function.update (loc ix sk bk rem key) .key (List.replicate m ()) = loc ix sk bk rem m := by
  funext d; cases d <;> simp [loc, locT, wst, rsts, rstsI]

theorem loc_skip (ix sk bk rem key m : Nat) :
    Function.update (loc ix sk bk rem key) .skip (List.replicate m ()) = loc ix m bk rem key := by
  funext d; cases d <;> simp [loc, locT, wst, rsts, rstsI]

theorem loc_idx (ix sk bk rem key m : Nat) :
    Function.update (loc ix sk bk rem key) .idx (List.replicate m ()) = loc m sk bk rem key := by
  funext d; cases d <;> simp [loc, locT, wst, rsts, rstsI]

theorem loc_bk3 (ix sk bk rem key m : Nat) :
    Function.update (loc ix sk bk rem key) .bk3 (List.replicate m ()) = loc ix sk m rem key := by
  funext d; cases d <;> simp [loc, locT, wst, rsts, rstsI]

theorem vfl_flag_val (ix fl key : Nat) : vfl ix fl key .flag = List.replicate fl () := rfl

theorem vfl_flag (ix fl key m : Nat) :
    Function.update (vfl ix fl key) .flag (List.replicate m ()) = vfl ix m key := by
  funext d; cases d <;> simp [vfl, vflT, wst, rsts, rstsI]

theorem vflT_flag_val (ix fl key tag : Nat) :
    vflT ix fl key tag .flag = List.replicate fl () := rfl

theorem vflT_keyTag_val (ix fl key tag : Nat) :
    vflT ix fl key tag .keyTag = List.replicate tag () := rfl

theorem vflT_flag (ix fl key tag m : Nat) :
    Function.update (vflT ix fl key tag) .flag (List.replicate m ()) = vflT ix m key tag := by
  funext d; cases d <;> simp [vflT, wst, rsts, rstsI]

theorem vflT_key (ix fl key tag m : Nat) :
    Function.update (vflT ix fl key tag) .key (List.replicate m ()) = vflT ix fl m tag := by
  funext d; cases d <;> simp [vflT, wst, rsts, rstsI]

theorem vflT_keyTag (ix fl key tag m : Nat) :
    Function.update (vflT ix fl key tag) .keyTag (List.replicate m ())
      = vflT ix fl key m := by
  funext d; cases d <;> simp [vflT, wst, rsts, rstsI]

theorem vflT_loc (ix key : Nat) : vflT ix 0 key 0 = loc ix 0 0 0 key := by
  funext d; cases d <;> simp [vflT, loc, locT, wst, rsts, rstsI]

theorem locT_wkey (ix : Nat) (k : Nat ⊕ Nat) :
    locT ix 0 0 0 (idxOf k) (tagOf k) = wkey (rsts ix 0 0) k 0 0 := rfl

theorem locI_loc (ix sk bk rem key : Nat) : locI ix sk bk 0 rem key = loc ix sk bk rem key :=
  rfl

theorem locT_c0 (ix sk bk rem key tag m : Nat) :
    Function.update (locT ix sk bk rem key tag) .c0 (List.replicate m ())
      = locT ix sk bk m key tag := by
  funext d; cases d <;> simp [locT, wst, rsts, rstsI]

theorem locT_c1 (ix sk bk rem key tag m : Nat) :
    Function.update (locT ix sk bk rem key tag) .c1 (List.replicate m ())
      = locTI ix sk bk m rem key tag := by
  funext d; cases d <;> simp [locT, locTI, wst, rsts, rstsI]

theorem locT_key (ix sk bk rem key tag m : Nat) :
    Function.update (locT ix sk bk rem key tag) .key (List.replicate m ())
      = locT ix sk bk rem m tag := by
  funext d; cases d <;> simp [locT, wst, rsts, rstsI]

theorem locT_keyTag (ix sk bk rem key tag m : Nat) :
    Function.update (locT ix sk bk rem key tag) .keyTag (List.replicate m ())
      = locT ix sk bk rem key m := by
  funext d; cases d <;> simp [locT, wst, rsts, rstsI]

theorem locTI_c0 (ix sk bk n1 rem key tag m : Nat) :
    Function.update (locTI ix sk bk n1 rem key tag) .c0 (List.replicate m ())
      = locTI ix sk bk n1 m key tag := by
  funext d; cases d <;> simp [locTI, wst, rstsI]

theorem locTI_c1 (ix sk bk n1 rem key tag m : Nat) :
    Function.update (locTI ix sk bk n1 rem key tag) .c1 (List.replicate m ())
      = locTI ix sk bk m rem key tag := by
  funext d; cases d <;> simp [locTI, wst, rstsI]

theorem locTI_key (ix sk bk n1 rem key tag m : Nat) :
    Function.update (locTI ix sk bk n1 rem key tag) .key (List.replicate m ())
      = locTI ix sk bk n1 rem m tag := by
  funext d; cases d <;> simp [locTI, wst, rstsI]

theorem locTI_keyTag (ix sk bk n1 rem key tag m : Nat) :
    Function.update (locTI ix sk bk n1 rem key tag) .keyTag (List.replicate m ())
      = locTI ix sk bk n1 rem key m := by
  funext d; cases d <;> simp [locTI, wst, rstsI]

theorem locTI_skip (ix sk bk n1 rem key tag m : Nat) :
    Function.update (locTI ix sk bk n1 rem key tag) .skip (List.replicate m ())
      = locTI ix m bk n1 rem key tag := by
  funext d; cases d <;> simp [locTI, wst, rstsI]

theorem locTI_locI (ix sk bk n1 rem key : Nat) :
    locTI ix sk bk n1 rem key 0 = locI ix sk bk n1 rem key := rfl

theorem locTI_locT (ix sk bk rem key tag : Nat) :
    locTI ix sk bk 0 rem key tag = locT ix sk bk rem key tag := rfl

theorem locTI_c1_val (ix sk bk n1 rem key tag : Nat) :
    locTI ix sk bk n1 rem key tag .c1 = List.replicate n1 () := rfl

theorem locTI_skip_val (ix sk bk n1 rem key tag : Nat) :
    locTI ix sk bk n1 rem key tag .skip = List.replicate sk () := rfl

theorem loc_c1 (ix sk bk rem key m : Nat) :
    Function.update (loc ix sk bk rem key) .c1 (List.replicate m ())
      = locI ix sk bk m rem key := by
  funext d; cases d <;> simp [loc, locT, locI, locTI, wst, rsts, rstsI]

theorem locI_c0 (ix sk bk n1 rem key m : Nat) :
    Function.update (locI ix sk bk n1 rem key) .c0 (List.replicate m ())
      = locI ix sk bk n1 m key := by
  funext d; cases d <;> simp [locI, locTI, wst, rstsI]

theorem locI_c1 (ix sk bk n1 rem key m : Nat) :
    Function.update (locI ix sk bk n1 rem key) .c1 (List.replicate m ())
      = locI ix sk bk m rem key := by
  funext d; cases d <;> simp [locI, locTI, wst, rstsI]

theorem locI_skip (ix sk bk n1 rem key m : Nat) :
    Function.update (locI ix sk bk n1 rem key) .skip (List.replicate m ())
      = locI ix m bk n1 rem key := by
  funext d; cases d <;> simp [locI, locTI, wst, rstsI]

theorem locI_key (ix sk bk n1 rem key m : Nat) :
    Function.update (locI ix sk bk n1 rem key) .key (List.replicate m ())
      = locI ix sk bk n1 rem m := by
  funext d; cases d <;> simp [locI, locTI, wst, rstsI]

theorem locI_c0_val (ix sk bk n1 rem key : Nat) :
    locI ix sk bk n1 rem key .c0 = List.replicate rem () := rfl

theorem locI_c1_val (ix sk bk n1 rem key : Nat) :
    locI ix sk bk n1 rem key .c1 = List.replicate n1 () := rfl

theorem locI_skip_val (ix sk bk n1 rem key : Nat) :
    locI ix sk bk n1 rem key .skip = List.replicate sk () := rfl

theorem loc_noCtr : loc 0 0 0 0 0 = noCtr := by
  funext d; cases d <;> rfl

/-- **The round hands its configuration to the scan**: with the skip countdown spent, the
subject list's count dropped and the source read, the counters are exactly the scan's — a key
over the round's own base. -/
theorem loc_wkey (ix src : Nat) :
    loc ix 0 0 0 src = wkey (rsts ix 0 0) (Sum.inl src) 0 0 := rfl

theorem wkey_loc (ix src : Nat) :
    wkey (rsts ix 0 0) (Sum.inl src) 0 0 = loc ix 0 0 0 src := rfl

theorem loc_c0_val (ix sk bk rem key : Nat) : loc ix sk bk rem key .c0 = List.replicate rem () :=
  rfl

theorem loc_skip_val (ix sk bk rem key : Nat) :
    loc ix sk bk rem key .skip = List.replicate sk () := rfl

theorem loc_idx_val (ix sk bk rem key : Nat) :
    loc ix sk bk rem key .idx = List.replicate ix () := rfl

theorem loc_bk3_val (ix sk bk rem key : Nat) :
    loc ix sk bk rem key .bk3 = List.replicate bk () := rfl

theorem loc_uses (ix sk bk rem key : Nat) (d : Ctr) (hd : fRRule.uses d = true) :
    loc ix sk bk rem key d = [] := by
  revert hd
  cases d <;> simp [loc, locT, wst, rsts, rstsI, fRRule, fRTargets, fRTarget, fListAt, fNumAt, prodF, listF,
    unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem loc_uses_states (ix sk bk key : Nat) (d : Ctr) (hd : fRStates.uses d = true) :
    loc ix sk bk 0 key d = [] := by
  revert hd
  cases d <;> simp [loc, locT, wst, rsts, rstsI, fRStates, fRState, fListAt, fStateAt, fNumAt, tagF, listF,
    unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem loc_uses_letters (ix sk bk key : Nat) (d : Ctr) (hd : fRLetters.uses d = true) :
    loc ix sk bk 0 key d = [] := by
  revert hd
  cases d <;> simp [loc, locT, wst, rsts, rstsI, fRLetters, fListAt, fNumAt, listF, unaryF, usesAdd,
    usesNone, lstCtr]

/-! ## A sweep: one repeated check, generically

Round `i` of a sweep locates the `i`-th item the check applies to, scans the table for its
key, and either advances the index or rejects. Only locating an item differs between checks,
so that — and finding none left — enter as hypotheses. -/

section Sweep

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {base : Ctr → List Unit}
variable {α : Type} {enc : α → List Bool} {cost : α → Nat} {ix tg : α → Nat}

/-- The configuration a round reaches once its item has been located and the table scanned.
The key is **tagged**: its index is on `key` and its tag on `keyTag`, so a serialized state is
as good a key as a bare number. -/
theorem sw_round_scan (site : SwSite Λ) (hs : SwOk M site)
    (htbl : TblGenOk M site.tbl enc cost ix tg) (bs pre mid r1 : List Bool) (as : List α)
    (p : Nat) (hbs : bs = pre ++ mid)
    (hmid : mid = encNum as.length ++ (as.flatMap enc ++ r1))
    (hpre : ∀ (i ki ti : Nat), RunsTo M p (cfg .start site.tbl.pre bs [] (locT i 0 0 0 ki ti))
      (cfg .start site.tbl.tl1 mid pre.reverse (locT i 0 0 0 ki ti)))
    (hasle : as.length ≤ bs.length) (hitems : ∀ i ∈ as.map ix, i ≤ bs.length)
    (lb i : Nat) (k : Nat ⊕ Nat) (hkle : idxOf k ≤ bs.length)
    (hloc : ∃ (j : Nat) (inp o : List Bool), j ≤ lb ∧ o.reverse ++ inp = bs ∧
      RunsTo M j (cfg .start site.entry bs [] (loc i i 0 0 0))
        (cfg .start site.tbl.park inp o (locT i 0 0 0 (idxOf k) (tagOf k)))) :
    ∃ (j : Nat), j ≤ lb + p + (5 * bs.length + 5 + (as.length + 1) * (10 * bs.length + 44)) ∧
      RunsTo M j (cfg .start site.entry bs [] (loc i i 0 0 0))
        (cfg .start site.rvd [] bs.reverse
          (vflT i (countHits (idxOf k) (tagOf k) ix tg as) (idxOf k) (tagOf k))) := by
  obtain ⟨j1, inp, o, hj1, hsplit, hrun1⟩ := hloc
  obtain ⟨j2, hj2, hrun2⟩ := table_scan_gen (base := rsts i 0 0) site.tbl htbl
    k as bs pre mid r1 inp o p 0 hbs hmid hsplit (hpre i (idxOf k) (tagOf k))
  have hsb : scanBoundG (idxOf k) (as.map ix)
      ≤ (as.length + 1) * (10 * bs.length + 44) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.scanBoundG_le (idxOf k) bs.length hkle
      (as.map ix) hitems
    rw [List.length_map] at h
    exact h
  rw [hs.hcont] at hrun2
  refine ⟨j1 + j2, by omega, ?_⟩
  rw [Nat.zero_add] at hrun2
  exact RunsTo.trans hrun1 hrun2

/-- **A round's bookkeeping**, once its verdict has been taken: the key and its tag are
cleared, the index is advanced, and the encoding is restored for the next round. -/
theorem sw_round_tail (site : SwSite Λ) (hs : SwOk M site) (bs : List Bool)
    (i key tag : Nat) (hkey : key ≤ bs.length) (hitag : tag ≤ bs.length)
    (hile : i ≤ bs.length) :
    ∃ (j : Nat), j ≤ 6 * bs.length + 10 ∧
      RunsTo M j (cfg .start site.clrK [] bs.reverse (vflT i 0 key tag))
        (cfg .start site.entry bs [] (loc (i + 1) (i + 1) 0 0 0)) := by
  have hv3 : RunsTo M (key + 1) (cfg .start site.clrK [] bs.reverse (vflT i 0 key tag))
      (cfg .start site.clrKT [] bs.reverse (vflT i 0 0 tag)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := M) (L := site.clrK)
      (cont := site.clrKT) (d := Ctr.key) hs.hclrK key .start [] bs.reverse
      (vflT i 0 key tag) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, vflT_key] at h'
    exact h'
  have hv3' : RunsTo M (tag + 1) (cfg .start site.clrKT [] bs.reverse (vflT i 0 0 tag))
      (cfg .start site.inc [] bs.reverse (loc i 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := M) (L := site.clrKT)
      (cont := site.inc) (d := Ctr.keyTag) hs.hclrKT tag .start [] bs.reverse
      (vflT i 0 0 tag) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, vflT_keyTag,
      vflT_loc] at h'
    exact h'
  have hv4 : RunsTo M 1 (cfg .start site.inc [] bs.reverse (loc i 0 0 0 0))
      (cfg .start site.rstA [] bs.reverse (loc (i + 1) 0 0 0 0)) := by
    have h' := step_push (M := M) site.inc site.rstA (d := Ctr.idx) hs.hinc .start []
      bs.reverse (loc i 0 0 0 0)
    rw [show (() :: loc i 0 0 0 0 Ctr.idx) = List.replicate (i + 1) () from by
      rw [loc_idx_val]; exact (List.replicate_succ ..).symm, loc_idx] at h'
    exact RunsTo.one h'
  have hv5 : RunsTo M (bs.reverse.length + 1)
      (cfg .start site.rstA [] bs.reverse (loc (i + 1) 0 0 0 0))
      (cfg .start site.dupI bs [] (loc (i + 1) 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := M) (L := site.rstA)
      (cont := site.dupI) hs.hrstA bs.reverse .start [] (loc (i + 1) 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil] at h'
    exact h'
  have hv6 : RunsTo M (i + 1 + 1) (cfg .start site.dupI bs [] (loc (i + 1) 0 0 0 0))
      (cfg .start site.cpI bs [] (loc 0 (i + 1) (i + 1) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := M) (L := site.dupI)
      (cont := site.cpI) (src := Ctr.idx) (d₁ := Ctr.skip) (d₂ := Ctr.bk3) hs.hdupI (by decide)
      (by decide) (by decide) (i + 1) .start bs [] (loc (i + 1) 0 0 0 0) rfl
    simp only [show loc (i + 1) 0 0 0 0 Ctr.skip = ([] : List Unit) from rfl,
      show loc (i + 1) 0 0 0 0 Ctr.bk3 = ([] : List Unit) from rfl, List.append_nil] at h'
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_idx, loc_skip, loc_bk3] at h'
    exact h'
  have hv7 : RunsTo M (i + 1 + 1) (cfg .start site.cpI bs [] (loc 0 (i + 1) (i + 1) 0 0))
      (cfg .start site.entry bs [] (loc (i + 1) (i + 1) 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := M) (L := site.cpI)
      (cont := site.entry) (src := Ctr.bk3) (dst := Ctr.idx) hs.hcpI (by decide) (i + 1) .start
      bs [] (loc 0 (i + 1) (i + 1) 0 0) rfl
    simp only [show loc 0 (i + 1) (i + 1) 0 0 Ctr.idx = ([] : List Unit) from rfl,
      List.append_nil] at h'
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_bk3, loc_idx] at h'
    exact h'
  refine ⟨(key + 1) + (tag + 1) + 1 + (bs.reverse.length + 1) + (i + 1 + 1) + (i + 1 + 1),
    by rw [List.length_reverse]; omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hv3 hv3') hv4)
    hv5) hv6) hv7

/-- **The membership verdict**: a key in the table continues to the bookkeeping, one that is
not rejects. This is the plain shape, used by every scope check. -/
theorem verdict_plain (site : SwSite Λ) (bs : List Bool)
    (hrvd : M site.rvd = flagContStmt site.clrF)
    (hclrF : M site.clrF = clearStmt .flag site.clrF site.clrK) (i m key tag : Nat) :
    (0 < m → ∃ (j : Nat), j ≤ m + 1 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 key tag))) ∧
    (m = 0 → ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ 1 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag)) c ∧ Halted M c ∧
      accepts c = false) := by
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    subst hm'
    have h1 : RunsTo M 1 (cfg .start site.rvd [] bs.reverse (vflT i (m' + 1) key tag))
        (cfg .start site.clrF [] bs.reverse (vflT i m' key tag)) := by
      have h' := step_flagCont_cons (M := M) site.rvd site.clrF hrvd .start [] bs.reverse
        (vflT i (m' + 1) key tag) (List.replicate m' ())
        (by rw [vflT_flag_val]; exact List.replicate_succ ..)
      rw [vflT_flag] at h'
      exact RunsTo.one h'
    have h2 : RunsTo M (m' + 1) (cfg .start site.clrF [] bs.reverse (vflT i m' key tag))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 key tag)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := M) (L := site.clrF)
        (cont := site.clrK) (d := Ctr.flag) hclrF m' .start [] bs.reverse
        (vflT i m' key tag) rfl
      rw [show ([] : List Unit) = List.replicate 0 () from rfl, vflT_flag] at h'
      exact h'
    exact ⟨1 + (m' + 1), by omega, RunsTo.trans h1 h2⟩
  · intro hm
    subst hm
    exact ⟨1, hlt .reject [] bs.reverse (vflT i 0 key tag), le_rfl,
      RunsTo.one (step_flagCont_nil (M := M) site.rvd site.clrF hrvd .start [] bs.reverse
        (vflT i 0 key tag) rfl),
      Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, by
        rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp⟩

/-- **The membership-and-right-tag verdict**: the key must be in the table **and** carry the
`r` tag. That second test is `Checker.edgeNoRoot` for one obligation — no scan, just the tag
the key was read with. -/
theorem verdict_tagged (site : SwSite Λ) (bs : List Bool) (rvdT : Λ)
    (hrvd : M site.rvd = flagContStmt rvdT)
    (hrvdT : M rvdT = flagContOn .keyTag site.clrF)
    (hclrF : M site.clrF = clearStmt .flag site.clrF site.clrK) (i m key tag : Nat) :
    ((0 < m ∧ 0 < tag) → ∃ (j : Nat) (tt : Nat), j ≤ m + 2 ∧ tt < tag ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 key tt))) ∧
    (¬ (0 < m ∧ 0 < tag) → ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ 2 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag)) c ∧ Halted M c ∧
      accepts c = false) := by
  refine ⟨?_, ?_⟩
  · intro ⟨hm, ht⟩
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨t', ht'⟩ : ∃ t', tag = t' + 1 := ⟨tag - 1, by omega⟩
    subst hm'
    subst ht'
    have h1 : RunsTo M 1 (cfg .start site.rvd [] bs.reverse (vflT i (m' + 1) key (t' + 1)))
        (cfg .start rvdT [] bs.reverse (vflT i m' key (t' + 1))) := by
      have h' := step_flagCont_cons (M := M) site.rvd rvdT hrvd .start [] bs.reverse
        (vflT i (m' + 1) key (t' + 1)) (List.replicate m' ())
        (by rw [vflT_flag_val]; exact List.replicate_succ ..)
      rw [vflT_flag] at h'
      exact RunsTo.one h'
    have h2 : RunsTo M 1 (cfg .start rvdT [] bs.reverse (vflT i m' key (t' + 1)))
        (cfg .start site.clrF [] bs.reverse (vflT i m' key t')) := by
      have h' := step_flagContOn_cons (M := M) (d := Ctr.keyTag) rvdT site.clrF hrvdT .start []
        bs.reverse (vflT i m' key (t' + 1)) (List.replicate t' ())
        (by rw [vflT_keyTag_val]; exact List.replicate_succ ..)
      rw [vflT_keyTag] at h'
      exact RunsTo.one h'
    have h3 : RunsTo M (m' + 1) (cfg .start site.clrF [] bs.reverse (vflT i m' key t'))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 key t')) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := M) (L := site.clrF)
        (cont := site.clrK) (d := Ctr.flag) hclrF m' .start [] bs.reverse
        (vflT i m' key t') rfl
      rw [show ([] : List Unit) = List.replicate 0 () from rfl, vflT_flag] at h'
      exact h'
    exact ⟨1 + 1 + (m' + 1), t', by omega, by omega, RunsTo.trans (RunsTo.trans h1 h2) h3⟩
  · intro hbad
    by_cases hm : m = 0
    · subst hm
      exact ⟨1, hlt .reject [] bs.reverse (vflT i 0 key tag), by omega,
        RunsTo.one (step_flagCont_nil (M := M) site.rvd rvdT hrvd .start [] bs.reverse
          (vflT i 0 key tag) rfl),
        Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, by
          rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp⟩
    · have htag : tag = 0 := by
        by_contra hne
        exact hbad ⟨by omega, by omega⟩
      subst htag
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      subst hm'
      have h1 : RunsTo M 1 (cfg .start site.rvd [] bs.reverse (vflT i (m' + 1) key 0))
          (cfg .start rvdT [] bs.reverse (vflT i m' key 0)) := by
        have h' := step_flagCont_cons (M := M) site.rvd rvdT hrvd .start [] bs.reverse
          (vflT i (m' + 1) key 0) (List.replicate m' ())
          (by rw [vflT_flag_val]; exact List.replicate_succ ..)
        rw [vflT_flag] at h'
        exact RunsTo.one h'
      exact ⟨1 + 1, hlt .reject [] bs.reverse (vflT i m' key 0), by omega,
        RunsTo.trans h1 (RunsTo.one (step_flagContOn_nil (M := M) (d := Ctr.keyTag) rvdT
          site.clrF hrvdT .start [] bs.reverse (vflT i m' key 0) rfl)),
        Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, by
          rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp⟩

/-- **The membership-and-root verdict**: the key must be in the table **and** carry **no**
tag — which is `Sum.isLeft` for a serialized state, decided from the tag the key was read
with, with no second scan. `verdict_tagged`'s mirror. -/
theorem verdict_left (site : SwSite Λ) (bs : List Bool) (rvdT : Λ)
    (hrvd : M site.rvd = flagContStmt rvdT)
    (hrvdT : M rvdT = emptyContOn .keyTag site.clrF)
    (hclrF : M site.clrF = clearStmt .flag site.clrF site.clrK) (i m key tag : Nat) :
    ((0 < m ∧ tag = 0) → ∃ (j : Nat), j ≤ m + 2 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 key 0))) ∧
    (¬ (0 < m ∧ tag = 0) → ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ 2 ∧
      RunsTo M j (cfg .start site.rvd [] bs.reverse (vflT i m key tag)) c ∧ Halted M c ∧
      accepts c = false) := by
  refine ⟨?_, ?_⟩
  · intro ⟨hm, ht⟩
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    subst hm'
    subst ht
    have h1 : RunsTo M 1 (cfg .start site.rvd [] bs.reverse (vflT i (m' + 1) key 0))
        (cfg .start rvdT [] bs.reverse (vflT i m' key 0)) := by
      have h' := step_flagCont_cons (M := M) site.rvd rvdT hrvd .start [] bs.reverse
        (vflT i (m' + 1) key 0) (List.replicate m' ())
        (by rw [vflT_flag_val]; exact List.replicate_succ ..)
      rw [vflT_flag] at h'
      exact RunsTo.one h'
    have h2 : RunsTo M 1 (cfg .start rvdT [] bs.reverse (vflT i m' key 0))
        (cfg .start site.clrF [] bs.reverse (vflT i m' key 0)) :=
      RunsTo.one (step_emptyContOn_nil (M := M) (d := Ctr.keyTag) rvdT site.clrF hrvdT .start []
        bs.reverse (vflT i m' key 0) rfl)
    have h3 : RunsTo M (m' + 1) (cfg .start site.clrF [] bs.reverse (vflT i m' key 0))
        (cfg .start site.clrK [] bs.reverse (vflT i 0 key 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := M) (L := site.clrF)
        (cont := site.clrK) (d := Ctr.flag) hclrF m' .start [] bs.reverse
        (vflT i m' key 0) rfl
      rw [show ([] : List Unit) = List.replicate 0 () from rfl, vflT_flag] at h'
      exact h'
    exact ⟨1 + 1 + (m' + 1), by omega, RunsTo.trans (RunsTo.trans h1 h2) h3⟩
  · intro hbad
    by_cases hm : m = 0
    · subst hm
      exact ⟨1, hlt .reject [] bs.reverse (vflT i 0 key tag), by omega,
        RunsTo.one (step_flagCont_nil (M := M) site.rvd rvdT hrvd .start [] bs.reverse
          (vflT i 0 key tag) rfl),
        Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, by
          rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp⟩
    · obtain ⟨t', ht'⟩ : ∃ t', tag = t' + 1 := ⟨tag - 1, by
        rcases Nat.eq_zero_or_pos tag with h | h
        · exact absurd ⟨by omega, h⟩ hbad
        · omega⟩
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      subst hm'
      subst ht'
      have h1 : RunsTo M 1 (cfg .start site.rvd [] bs.reverse (vflT i (m' + 1) key (t' + 1)))
          (cfg .start rvdT [] bs.reverse (vflT i m' key (t' + 1))) := by
        have h' := step_flagCont_cons (M := M) site.rvd rvdT hrvd .start [] bs.reverse
          (vflT i (m' + 1) key (t' + 1)) (List.replicate m' ())
          (by rw [vflT_flag_val]; exact List.replicate_succ ..)
        rw [vflT_flag] at h'
        exact RunsTo.one h'
      refine ⟨1 + 1, hlt .reject [] bs.reverse
        (Function.update (vflT i m' key (t' + 1)) Ctr.keyTag (List.replicate t' ())),
        by omega, RunsTo.trans h1 (RunsTo.one (step_emptyContOn_cons (M := M) (d := Ctr.keyTag)
          rvdT site.clrF hrvdT .start [] bs.reverse (vflT i m' key (t' + 1))
          (List.replicate t' ()) (by rw [vflT_keyTag_val]; exact List.replicate_succ ..))),
        Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, by
          rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp⟩

/-- **The end of a sweep**: nothing left to check, so what is left of the input is parked, the
index is cleared, the encoding is restored, and the next pass begins **with the configuration
it expects**. -/
theorem sw_exhaust (site : SwSite Λ) (hs : SwOk M site) (bs : List Bool) (lb i : Nat)
    (hile : i ≤ bs.length)
    (hexh : ∃ (j : Nat) (inp o : List Bool), j ≤ lb ∧ o.reverse ++ inp = bs ∧
      RunsTo M j (cfg .start site.entry bs [] (loc i i 0 0 0))
        (cfg .start site.exh inp o (loc i 0 0 0 0))) :
    ∃ (j : Nat), j ≤ lb + (3 * bs.length + 4) ∧
      RunsTo M j (cfg .start site.entry bs [] (loc i i 0 0 0))
        (cfg .start site.next bs [] (loc 0 0 0 0 0)) := by
  obtain ⟨j1, inp, o, hj1, hsplit, hrun1⟩ := hexh
  have hrev : (inp.reverse ++ o).reverse = bs := by
    rw [List.reverse_append, List.reverse_reverse, hsplit]
  have h2 := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := M) hs.hexh inp .start o
    (loc i 0 0 0 0)
  have h3 : RunsTo M (i + 1)
      (cfg .start site.xclr [] (inp.reverse ++ o) (loc i 0 0 0 0))
      (cfg .start site.xrst [] (inp.reverse ++ o) (loc 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := M) (L := site.xclr)
      (cont := site.xrst) (d := Ctr.idx) hs.hxclr i .start [] (inp.reverse ++ o)
      (loc i 0 0 0 0) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_idx] at h'
    exact h'
  have h4 : RunsTo M ((inp.reverse ++ o).length + 1)
      (cfg .start site.xrst [] (inp.reverse ++ o) (loc 0 0 0 0 0))
      (cfg .start site.next bs [] (loc 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := M) (L := site.xrst)
      (cont := site.next) hs.hxrst (inp.reverse ++ o) .start [] (loc 0 0 0 0 0)
    rw [List.append_nil, hrev] at h'
    exact h'
  have hlen1 : inp.length ≤ bs.length := by
    rw [← hsplit, List.length_append]
    omega
  have hlen2 : (inp.reverse ++ o).length = bs.length := by
    rw [← hsplit]
    simp only [List.length_append, List.length_reverse]
    omega
  refine ⟨j1 + (inp.length + 1) + (i + 1) + ((inp.reverse ++ o).length + 1), by omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans hrun1 h2) h3) h4

/-! ### Locating the item a round checks

A traversal's subject list dispatches each item: with `s` keys still to skip, an item either
consumes its own keys and returns to the loop, or tees the key this round wants. Those two are
the hypotheses; the walk over the list is proved once, here, for any of them. An item may
carry **several** keys — a rule's targets — so the index runs over the flattened key list. -/

/-- **Locating a key.** The subject list is read by a specification (the compiled field's), so
nothing needs a round-trip: each item's own read is a hypothesis. -/
theorem locate_gen {α : Type} (loop dsp park cont : Λ) (keys : α → List (Nat ⊕ Nat))
    (spec : List Bool → Option (α × List Bool)) (L sb tb : Nat)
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
        (cfg .start park inp (c.reverse ++ o) (locT i 0 0 0 (idxOf k) (tagOf k)))) :
    ∀ (as : List α) (x y o : List Bool) (s i : Nat) (k : Nat ⊕ Nat), x.length ≤ L →
      as.length ≤ L → decCountB spec as.length x = some (as, y) →
      (as.flatMap keys)[s]? = some k →
      ∃ (j : Nat) (c inp : List Bool), j ≤ as.length * (sb + 1) + (tb + 1) ∧ x = c ++ inp ∧
        RunsTo M j (cfg .start loop x o (loc i s 0 as.length 0))
          (cfg .start park inp (c.reverse ++ o)
            (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  intro as
  induction as with
  | nil => intro x y o s i k _ _ _ hk; simp at hk
  | cons a as ih =>
    intro x y o s i k hxL hasL hc hk
    simp only [List.length_cons] at hasL
    rw [List.flatMap_cons] at hk
    have hlen : (a :: as).length = as.length + 1 := by simp
    rw [hlen, decCountB] at hc
    have hmul : (as.length + 1) * (sb + 1) = as.length * (sb + 1) + (sb + 1) :=
      Nat.succ_mul as.length (sb + 1)
    rw [hlen]
    cases h1 : spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB spec as.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : spec x = some (a, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB spec as.length w.2 = some (as, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        have hpop : RunsTo M 1 (cfg .start loop x o (loc i s 0 (as.length + 1) 0))
            (cfg .start dsp x o (loc i s 0 as.length 0)) := by
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := M) loop dsp
            cont Ctr.c0 hloop .start x o (loc i s 0 (as.length + 1) 0)
            (List.replicate as.length ()) (by rw [loc_c0_val]; exact List.replicate_succ ..)
          rw [loc_c0] at h
          exact RunsTo.one h
        by_cases hs : s < (keys a).length
        · -- this item carries the key
          have hka : (keys a)[s]? = some k := by
            rw [List.getElem?_append_left hs] at hk
            exact hk
          obtain ⟨j, c, inp, hj, hsplit, hrun⟩ :=
            htee a x w.2 o s as.length i k hxL (by omega) h1' hka
          exact ⟨1 + j, c, inp, by omega, hsplit, RunsTo.trans hpop hrun⟩
        · -- skip it
          have hge : (keys a).length ≤ s := by omega
          have hk' : (as.flatMap keys)[s - (keys a).length]? = some k := by
            rw [List.getElem?_append_right hge] at hk
            exact hk
          obtain ⟨j1, c1, hj1, hsp1, hrun1⟩ :=
            hskip a x w.2 o (s - (keys a).length) as.length i hxL (by omega) h1'
          rw [show s - (keys a).length + (keys a).length = s from by omega] at hrun1
          have hw2L : w.2.length ≤ L := by
            rw [hsp1, List.length_append] at hxL
            omega
          obtain ⟨j2, c2, inp, hj2, hsplit2, hrun2⟩ :=
            ih w.2 y (c1.reverse ++ o) (s - (keys a).length) i k hw2L (by omega) h2' hk'
          refine ⟨1 + j1 + j2, c1 ++ c2, inp, by omega, ?_, ?_⟩
          · rw [hsp1, hsplit2, List.append_assoc]
          · have hchain := RunsTo.trans (RunsTo.trans hpop hrun1) hrun2
            rw [List.reverse_append, List.append_assoc]
            exact hchain

/-- **Nothing left to check**: every item of the subject list is skipped and the loop ends. -/
theorem exhaust_gen {α : Type} (loop dsp cont : Λ) (keys : α → List (Nat ⊕ Nat))
    (spec : List Bool → Option (α × List Bool)) (L sb : Nat)
    (hloop : M loop = loopCtr .c0 dsp cont)
    (hskip : ∀ (a : α) (x x' o : List Bool) (s rem i : Nat), x.length ≤ L → rem ≤ L →
      spec x = some (a, x') →
      ∃ (j : Nat) (c : List Bool), j ≤ sb ∧ x = c ++ x' ∧ RunsTo M j
        (cfg .start dsp x o (loc i (s + (keys a).length) 0 rem 0))
        (cfg .start loop x' (c.reverse ++ o) (loc i s 0 rem 0))) :
    ∀ (as : List α) (x y o : List Bool) (s i : Nat), x.length ≤ L → as.length ≤ L →
      decCountB spec as.length x = some (as, y) → (as.flatMap keys).length ≤ s →
      ∃ (j : Nat) (c : List Bool), j ≤ as.length * (sb + 1) + 1 ∧ x = c ++ y ∧
        RunsTo M j (cfg .start loop x o (loc i s 0 as.length 0))
          (cfg .start cont y (c.reverse ++ o)
            (loc i (s - (as.flatMap keys).length) 0 0 0)) := by
  intro as
  induction as with
  | nil =>
    intro x y o s i _ _ hc _
    simp only [List.length_nil] at hc
    rw [decCountB] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    refine ⟨1, [], by simp, by simp, ?_⟩
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := M) loop dsp cont
      Ctr.c0 hloop .start x o (loc i s 0 0 0) rfl
    have hz : (([] : List α).flatMap keys).length = 0 := rfl
    rw [hz, List.reverse_nil, List.nil_append, Nat.sub_zero]
    exact RunsTo.one h
  | cons a as ih =>
    intro x y o s i hxL hasL hc hlen
    simp only [List.length_cons] at hasL
    rw [List.flatMap_cons, List.length_append] at hlen
    have hlenc : (a :: as).length = as.length + 1 := by simp
    rw [hlenc, decCountB] at hc
    have hmul : (as.length + 1) * (sb + 1) = as.length * (sb + 1) + (sb + 1) :=
      Nat.succ_mul as.length (sb + 1)
    rw [hlenc]
    cases h1 : spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB spec as.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : spec x = some (a, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB spec as.length w.2 = some (as, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        have hpop : RunsTo M 1 (cfg .start loop x o (loc i s 0 (as.length + 1) 0))
            (cfg .start dsp x o (loc i s 0 as.length 0)) := by
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := M) loop dsp
            cont Ctr.c0 hloop .start x o (loc i s 0 (as.length + 1) 0)
            (List.replicate as.length ()) (by rw [loc_c0_val]; exact List.replicate_succ ..)
          rw [loc_c0] at h
          exact RunsTo.one h
        obtain ⟨j1, c1, hj1, hsp1, hrun1⟩ :=
          hskip a x w.2 o (s - (keys a).length) as.length i hxL (by omega) h1'
        rw [show s - (keys a).length + (keys a).length = s from by omega] at hrun1
        have hw2L : w.2.length ≤ L := by
          rw [hsp1, List.length_append] at hxL
          omega
        obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ :=
          ih w.2 y (c1.reverse ++ o) (s - (keys a).length) i hw2L (by omega) h2' (by omega)
        refine ⟨1 + j1 + j2, c1 ++ c2, by omega, by rw [hsp1, hsp2, List.append_assoc], ?_⟩
        rw [show s - ((a :: as).flatMap keys).length
            = s - (keys a).length - (as.flatMap keys).length from by
              rw [List.flatMap_cons, List.length_append]; omega,
          List.reverse_append, List.append_assoc]
        exact RunsTo.trans (RunsTo.trans hpop hrun1) hrun2

/-- **One round, passing**: the item is located, the table scanned, the verdict taken, and the
index advanced — the next round's entry configuration. -/
theorem sw_round_pass (site : SwSite Λ) (hs : SwOk M site)
    (htbl : TblGenOk M site.tbl enc cost ix tg) (bs pre mid r1 : List Bool) (as : List α)
    (p : Nat) (hbs : bs = pre ++ mid)
    (hmid : mid = encNum as.length ++ (as.flatMap enc ++ r1))
    (hpre : ∀ (i ki ti : Nat), RunsTo M p (cfg .start site.tbl.pre bs [] (locT i 0 0 0 ki ti))
      (cfg .start site.tbl.tl1 mid pre.reverse (locT i 0 0 0 ki ti)))
    (hasle : as.length ≤ bs.length) (hitems : ∀ i ∈ as.map ix, i ≤ bs.length)
    (lb vb i : Nat) (k : Nat ⊕ Nat) (hkle : idxOf k ≤ bs.length) (hile : i ≤ bs.length)
    (hvb : vb ≤ bs.length + 2)
    (hloc : ∃ (j : Nat) (inp o : List Bool), j ≤ lb ∧ o.reverse ++ inp = bs ∧
      RunsTo M j (cfg .start site.entry bs [] (loc i i 0 0 0))
        (cfg .start site.tbl.park inp o (locT i 0 0 0 (idxOf k) (tagOf k))))
    (hgood : ∃ (j tt : Nat), j ≤ vb ∧ tt ≤ bs.length ∧ RunsTo M j
      (cfg .start site.rvd [] bs.reverse
        (vflT i (countHits (idxOf k) (tagOf k) ix tg as) (idxOf k) (tagOf k)))
      (cfg .start site.clrK [] bs.reverse (vflT i 0 (idxOf k) tt))) :
    ∃ (j : Nat), j ≤ swRound bs.length lb p ∧
      RunsTo M j (cfg .start site.entry bs [] (loc i i 0 0 0))
        (cfg .start site.entry bs [] (loc (i + 1) (i + 1) 0 0 0)) := by
  obtain ⟨j0, hj0, hrun0⟩ := sw_round_scan site hs htbl bs pre mid r1 as p hbs hmid hpre hasle
    hitems lb i k hkle hloc
  obtain ⟨j1, tt, hj1, httle, hrun1⟩ := hgood
  obtain ⟨j2, hj2, hrun2⟩ := sw_round_tail site hs bs i (idxOf k) tt hkle httle hile
  refine ⟨j0 + j1 + j2, ?_, RunsTo.trans (RunsTo.trans hrun0 hrun1) hrun2⟩
  have hmul : (as.length + 1) * (10 * bs.length + 44)
      ≤ (bs.length + 1) * (10 * bs.length + 44) := Nat.mul_le_mul_right _ (by omega)
  rw [swRound]
  omega

/-- **One round, failing**: the verdict rejects. -/
theorem sw_round_fail (site : SwSite Λ) (hs : SwOk M site)
    (htbl : TblGenOk M site.tbl enc cost ix tg) (bs pre mid r1 : List Bool) (as : List α)
    (p : Nat) (hbs : bs = pre ++ mid)
    (hmid : mid = encNum as.length ++ (as.flatMap enc ++ r1))
    (hpre : ∀ (i ki ti : Nat), RunsTo M p (cfg .start site.tbl.pre bs [] (locT i 0 0 0 ki ti))
      (cfg .start site.tbl.tl1 mid pre.reverse (locT i 0 0 0 ki ti)))
    (hasle : as.length ≤ bs.length) (hitems : ∀ i ∈ as.map ix, i ≤ bs.length)
    (lb vb i : Nat) (k : Nat ⊕ Nat) (hkle : idxOf k ≤ bs.length)
    (hvb : vb ≤ bs.length + 2)
    (hloc : ∃ (j : Nat) (inp o : List Bool), j ≤ lb ∧ o.reverse ++ inp = bs ∧
      RunsTo M j (cfg .start site.entry bs [] (loc i i 0 0 0))
        (cfg .start site.tbl.park inp o (locT i 0 0 0 (idxOf k) (tagOf k))))
    (hbad : ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ vb ∧ RunsTo M j
      (cfg .start site.rvd [] bs.reverse
        (vflT i (countHits (idxOf k) (tagOf k) ix tg as) (idxOf k) (tagOf k))) c ∧
      Halted M c ∧ accepts c = false) :
    ∃ (j : Nat) (c : TM2.Cfg alph Λ St), j ≤ swRound bs.length lb p ∧
      RunsTo M j (cfg .start site.entry bs [] (loc i i 0 0 0)) c ∧ Halted M c ∧
      accepts c = false := by
  obtain ⟨j0, hj0, hrun0⟩ := sw_round_scan site hs htbl bs pre mid r1 as p hbs hmid hpre hasle
    hitems lb i k hkle hloc
  obtain ⟨j1, c, hj1, hrun1, hhalt, hacc⟩ := hbad
  refine ⟨j0 + j1, c, ?_, RunsTo.trans hrun0 hrun1, hhalt, hacc⟩
  have hmul : (as.length + 1) * (10 * bs.length + 44)
      ≤ (bs.length + 1) * (10 * bs.length + 44) := Nat.mul_le_mul_right _ (by omega)
  rw [swRound]
  omega

/-- **A sweep is a pass.** One induction over the rounds left to run: each either advances
the index or rejects, and when the index has caught up the next pass gets exactly the
configuration it expects. The traversal enters only through `hlocate` and `hexhaust`, and the
**verdict** through `hgood` and `hbad` — so a new condition is a new traversal and a choice of
verdict, nothing else. -/
theorem sweep_pass (site : SwSite Λ) (hs : SwOk M site)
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
      ((ks.length + 1) * (swRound bs.length lb p + (3 * bs.length + 4))) (ks.all ok) := by
  have key : ∀ (n i : Nat), i ≤ ks.length → ks.length ≤ i + n →
      ∃ (j : Nat) (c : TM2.Cfg alph Λ St),
        j ≤ (n + 1) * (swRound bs.length lb p + (3 * bs.length + 4)) ∧
        runSteps M j (cfg .start site.entry bs [] (loc i i 0 0 0)) = some c ∧
        ((ks.drop i).all ok = true → c = cfg .start site.next bs [] (loc 0 0 0 0 0)) ∧
        ((ks.drop i).all ok = false → Halted M c ∧ accepts c = false) := by
    intro n
    induction n with
    | zero =>
      intro i hile hn
      have hi : i = ks.length := by omega
      subst hi
      obtain ⟨j, hj, hrun⟩ := sw_exhaust site hs bs lb ks.length (by omega) hexhaust
      refine ⟨j, cfg .start site.next bs [] (loc 0 0 0 0 0), by
        rw [swRound]; omega, hrun, fun _ => rfl, ?_⟩
      intro hbd
      rw [List.drop_eq_nil_of_le (by omega)] at hbd
      simp at hbd
    | succ n ih =>
      intro i hile hn
      by_cases hin : i < ks.length
      · have hki : ks[i]? = some ks[i] := List.getElem?_eq_getElem hin
        have hdrop : ks.drop i = ks[i] :: ks.drop (i + 1) := List.drop_eq_getElem_cons hin
        have hmem : ks[i] ∈ ks := List.getElem_mem hin
        have hkile : idxOf ks[i] ≤ bs.length := hkle ks[i] hmem
        have hmul : (n + 1 + 1) * (swRound bs.length lb p + (3 * bs.length + 4))
            = (n + 1) * (swRound bs.length lb p + (3 * bs.length + 4))
              + (swRound bs.length lb p + (3 * bs.length + 4)) := by
          rw [Nat.add_mul, Nat.one_mul]
        by_cases hok : ok ks[i] = true
        · obtain ⟨j1, hj1, hrun1⟩ := sw_round_pass site hs htbl bs pre mid r1 as p hbs hmid
            hpre hasle hitems lb vb i ks[i] hkile (by omega) hvb (hlocate i ks[i] hki)
            (hgood i ks[i] hmem hok)
          obtain ⟨j2, c, hj2, hrun2, hgood2, hbad2⟩ := ih (i + 1) (by omega) (by omega)
          refine ⟨j1 + j2, c, by omega, RunsTo.trans hrun1 hrun2, ?_, ?_⟩
          · intro hall
            exact hgood2 (by rw [hdrop, List.all_cons, hok, Bool.true_and] at hall; exact hall)
          · intro hall
            exact hbad2 (by rw [hdrop, List.all_cons, hok, Bool.true_and] at hall; exact hall)
        · simp only [Bool.not_eq_true] at hok
          obtain ⟨j1, c, hj1, hrun1, hhalt, hacc⟩ := sw_round_fail site hs htbl bs pre mid r1
            as p hbs hmid hpre hasle hitems lb vb i ks[i] hkile hvb (hlocate i ks[i] hki)
            (hbad i ks[i] hmem hok)
          refine ⟨j1, c, by omega, hrun1, ?_, fun _ => ⟨hhalt, hacc⟩⟩
          intro hall
          rw [hdrop, List.all_cons, hok] at hall
          simp at hall
      · have hi : i = ks.length := by omega
        subst hi
        obtain ⟨j, hj, hrun⟩ := sw_exhaust site hs bs lb ks.length (by omega) hexhaust
        refine ⟨j, cfg .start site.next bs [] (loc 0 0 0 0 0), ?_, hrun, fun _ => rfl, ?_⟩
        · have hpos : swRound bs.length lb p + (3 * bs.length + 4)
              ≤ (n + 1 + 1) * (swRound bs.length lb p + (3 * bs.length + 4)) :=
            Nat.le_mul_of_pos_left _ (by omega)
          have hfit : lb + (3 * bs.length + 4)
              ≤ swRound bs.length lb p + (3 * bs.length + 4) := by
            rw [swRound]
            omega
          omega
        · intro hbd
          rw [List.drop_eq_nil_of_le (by omega)] at hbd
          simp at hbd
  obtain ⟨j, c, hj, hrun, hgd, hbd⟩ := key ks.length 0 (by omega) (by omega)
  exact ⟨j, c, hj, hrun, by simpa using hgd, by simpa using hbd⟩

end Sweep

/-! ## The encoding, field by field

What the first three fields read, from the fact that the whole query was read. -/

theorem query_fields {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) :
    ∃ b1 b2 b3, fQStates.spec bs = some (t.1, b1) ∧ fQLetters.spec b1 = some (t.2.1, b2) ∧
      fQRules.spec b2 = some (t.2.2.1, b3) := by
  rw [← Grammar.fQuery_spec] at h
  rw [show fQuery.spec = prodSpec fQStates.spec (prodSpec fQLetters.spec
      (prodSpec fQRules.spec (prodSpec fQEdges.spec (prodSpec fQFinal.spec
        (prodSpec fQState.spec fQStack.spec))))) from rfl] at h
  simp only [prodSpec] at h
  cases h1 : fQStates.spec bs with
  | none => simp [h1] at h
  | some u1 =>
    simp only [h1] at h
    cases h2 : fQLetters.spec u1.2 with
    | none => simp [h2] at h
    | some u2 =>
      simp only [h2] at h
      cases h3 : fQRules.spec u2.2 with
      | none => simp [h3] at h
      | some u3 =>
        simp only [h3] at h
        cases h4 : fQEdges.spec u3.2 with
        | none => simp [h4] at h
        | some u4 =>
          simp only [h4] at h
          cases h5 : fQFinal.spec u4.2 with
          | none => simp [h5] at h
          | some u5 =>
            simp only [h5] at h
            cases h6 : fQState.spec u5.2 with
            | none => simp [h6] at h
            | some u6 =>
              simp only [h6] at h
              cases h7 : fQStack.spec u6.2 with
              | none => simp [h7] at h
              | some u7 =>
                simp only [h7, Option.some.injEq, Prod.mk.injEq] at h
                have ht1 : t.1 = u1.1 := by rw [← h.1]
                have ht2 : t.2.1 = u2.1 := by rw [← h.1]
                have ht3 : t.2.2.1 = u3.1 := by rw [← h.1]
                refine ⟨u1.2, u2.2, u3.2, ?_, ?_, ?_⟩
                · rw [ht1]
                · rw [ht2]
                  exact h2
                · rw [ht3]
                  exact h3

/-- A rule's source is the first thing its field reads. -/
theorem rule_source_bits {r : RuleTuple} {x rest : List Bool}
    (h : fRRule.spec x = some (r, rest)) : ∃ m1, x = encNum r.1 ++ m1 := by
  rw [show fRRule.spec = prodSpec specNum (prodSpec specNum fRTargets.spec) from rfl] at h
  simp only [prodSpec] at h
  cases h1 : specNum x with
  | none => simp [h1] at h
  | some v1 =>
    simp only [h1] at h
    cases h2 : specNum v1.2 with
    | none => simp [h2] at h
    | some v2 =>
      simp only [h2] at h
      cases h3 : fRTargets.spec v2.2 with
      | none => simp [h3] at h
      | some v3 =>
        simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
        refine ⟨v1.2, ?_⟩
        rw [show r.1 = v1.1 from by rw [← h.1]]
        exact Grammar.specNum_sound x v1.1 v1.2 h1

/-! ## Locating the item a round checks

One induction over the subject list: the loop and the dispatcher read the skipped rules with
the compiled rule field, and the item the round checks is read as the key. -/

theorem locate_run (ix : Nat) :
    ∀ (as : List RuleTuple) (sk : Nat) (r : RuleTuple) (x y o : List Bool),
      decCountB fRRule.spec as.length x = some (as, y) → as[sk]? = some r →
      ∃ (j : Nat) (c inp : List Bool),
        j ≤ 3 * x.length + 3 * as.length + 6 ∧ x = c ++ inp ∧ 2 * r.1 + 2 ≤ x.length ∧
        RunsTo tabProgram j
          (cfg .start (QLbl.lst ListSite.rrules LPos.loop) x o (loc ix sk 0 as.length 0))
          (cfg .start (QLbl.val VPos.park) inp (c.reverse ++ o) (loc ix 0 0 0 r.1)) := by
  intro as
  induction as with
  | nil => intro sk r x y o _ hr; simp at hr
  | cons a as ih =>
    intro sk r x y o hc hr
    have hlen : (a :: as).length = as.length + 1 := by simp
    rw [hlen] at hc
    rw [decCountB] at hc
    cases h1 : fRRule.spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB fRRule.spec as.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have hw1 : w.1 = a := hc.1.1
        have hw2 : w2.1 = as := hc.1.2
        have hy : w2.2 = y := hc.2
        have h1' : fRRule.spec x = some (a, w.2) := by rw [h1, ← hw1]
        have h2' : decCountB fRRule.spec as.length w.2 = some (as, y) := by
          rw [h2, ← hw2, ← hy]
        -- the loop dispatches this item
        have hpop : RunsTo tabProgram 1
            (cfg .start (QLbl.lst ListSite.rrules LPos.loop) x o
              (loc ix sk 0 (as.length + 1) 0))
            (cfg .start (QLbl.val VPos.dsp) x o (loc ix sk 0 as.length 0)) := by
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons
            (M := tabProgram) (QLbl.lst ListSite.rrules LPos.loop) (QLbl.val VPos.dsp)
            (QLbl.val VPos.exh) Ctr.c0 rfl .start x o (loc ix sk 0 (as.length + 1) 0)
            (List.replicate as.length ()) (by rw [loc_c0_val]; exact List.replicate_succ ..)
          rw [loc_c0] at h
          exact RunsTo.one h
        cases sk with
        | zero =>
          -- this is the item the round checks
          have har : a = r := by simpa using hr
          obtain ⟨m1, hm1⟩ := rule_source_bits (r := a) (x := x) (rest := w.2) h1'
          have hdsp : RunsTo tabProgram 1
              (cfg .start (QLbl.val VPos.dsp) x o (loc ix 0 0 as.length 0))
              (cfg .start (QLbl.val VPos.kn1) x o (loc ix 0 0 as.length 0)) :=
            RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil
              (M := tabProgram) (QLbl.val VPos.dsp) (QLbl.num NumSite.rrs NPos.p1)
              (QLbl.val VPos.kn1) Ctr.skip rfl .start x o (loc ix 0 0 as.length 0) rfl)
          have hkey : RunsTo tabProgram (2 * a.1 + 2)
              (cfg .start (QLbl.val VPos.kn1) x o (loc ix 0 0 as.length 0))
              (cfg .start (QLbl.val VPos.clr0) m1 ((encNum a.1).reverse ++ o)
                (loc ix 0 0 as.length a.1)) := by
            rw [hm1]
            have h := numCtr_run (M := tabProgram) (L1 := QLbl.val VPos.kn1)
              (L2 := QLbl.val VPos.kn2) (cont := QLbl.val VPos.clr0) (d := Ctr.key) rfl rfl
              a.1 m1 o (loc ix 0 0 as.length 0)
            have hk0 : loc ix 0 0 as.length 0 Ctr.key = ([] : List Unit) := rfl
            rw [hk0, show List.replicate a.1 () ++ ([] : List Unit)
              = List.replicate a.1 () from List.append_nil _, loc_key] at h
            exact h
          have hclr : RunsTo tabProgram (as.length + 1)
              (cfg .start (QLbl.val VPos.clr0) m1 ((encNum a.1).reverse ++ o)
                (loc ix 0 0 as.length a.1))
              (cfg .start (QLbl.val VPos.park) m1 ((encNum a.1).reverse ++ o)
                (loc ix 0 0 0 a.1)) := by
            have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := tabProgram)
              (L := QLbl.val VPos.clr0) (cont := QLbl.val VPos.park) (d := Ctr.c0) rfl
              as.length .start m1 ((encNum a.1).reverse ++ o) (loc ix 0 0 as.length a.1) rfl
            rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_c0] at h
            exact h
          have hxl : 2 * a.1 + 2 ≤ x.length := by
            rw [hm1, List.length_append, Grammar.length_encNum]
            omega
          refine ⟨1 + 1 + (2 * a.1 + 2) + (as.length + 1), encNum a.1, m1, ?_, hm1, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · rw [← har] at *
            exact hxl
          · rw [← har]
            exact RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) hkey) hclr
        | succ sk' =>
          -- skip this item
          have hdsp : RunsTo tabProgram 1
              (cfg .start (QLbl.val VPos.dsp) x o (loc ix (sk' + 1) 0 as.length 0))
              (cfg .start (QLbl.num NumSite.rrs NPos.p1) x o (loc ix sk' 0 as.length 0)) := by
            have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons
              (M := tabProgram) (QLbl.val VPos.dsp) (QLbl.num NumSite.rrs NPos.p1)
              (QLbl.val VPos.kn1) Ctr.skip rfl .start x o (loc ix (sk' + 1) 0 as.length 0)
              (List.replicate sk' ()) (by rw [loc_skip_val]; exact List.replicate_succ ..)
            rw [loc_skip] at h
            exact RunsTo.one h
          have hrule := fRRule_valid.run a x w.2 o (loc ix sk' 0 as.length 0) h1'
            (fun d hd => loc_uses ix sk' 0 as.length 0 d hd)
          obtain ⟨j', c', inp, hj', hsplit', hsrc', hrun'⟩ :=
            ih sk' r w.2 y ((fRRule.enc a).reverse ++ o) h2' (by simpa using hr)
          have hsound : x = fRRule.enc a ++ w.2 := fRRule_valid.sound a x w.2 h1'
          have hcost : fRRule.cost a ≤ 2 * (fRRule.enc a).length := fRRule_valid.cost_le a
          have hxlen : x.length = (fRRule.enc a).length + w.2.length := by
            rw [hsound, List.length_append]
          refine ⟨1 + 1 + fRRule.cost a + j', fRRule.enc a ++ c', inp, ?_, ?_, by omega, ?_⟩
          · simp only [List.length_cons]
            omega
          · rw [hsound, hsplit', List.append_assoc]
          · have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) hrule) hrun'
            rw [List.reverse_append, List.append_assoc]
            exact hchain

/-! ## A round's traversal

The declared states and letters are re-read with the compiler's own fields, and the rule
count is loaded onto the subject list's counter. -/

theorem passA_run {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) (ix sk : Nat) (o : List Bool) :
    ∃ (j : Nat) (c x y : List Bool),
      j ≤ 4 * bs.length + 2 ∧ bs = c ++ x ∧ t.2.2.1.length ≤ bs.length ∧
      decCountB fRRule.spec t.2.2.1.length x = some (t.2.2.1, y) ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs o (loc ix sk 0 0 0))
        (cfg .start (QLbl.lst ListSite.rrules LPos.loop) x (c.reverse ++ o)
          (loc ix sk 0 t.2.2.1.length 0)) := by
  obtain ⟨b1, b2, b3, hs1, hs2, hs3⟩ := query_fields h
  have hsound1 : bs = fRStates.enc t.1 ++ b1 := fRStates_valid.sound t.1 bs b1 hs1
  have hsound2 : b1 = fRLetters.enc t.2.1 ++ b2 := fRLetters_valid.sound t.2.1 b1 b2 hs2
  have hr1 := fRStates_valid.run t.1 bs b1 o (loc ix sk 0 0 0) hs1
    (fun d hd => loc_uses_states ix sk 0 0 d hd)
  have hr2 := fRLetters_valid.run t.2.1 b1 b2 ((fRStates.enc t.1).reverse ++ o)
    (loc ix sk 0 0 0) hs2 (fun d hd => loc_uses_letters ix sk 0 0 d hd)
  rw [show fQRules.spec = decListB fQRule.spec from rfl, decListB] at hs3
  cases hn : Stage.decNatBits b2 with
  | none => simp [hn] at hs3
  | some v =>
    simp only [hn] at hs3
    have hlen : t.2.2.1.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length fQRule.spec v.1 v.2 _ _ hs3
    have hb2 : b2 = encNum v.1 ++ v.2 := Grammar.specNum_sound b2 v.1 v.2 hn
    have hpref : RunsTo tabProgram (2 * v.1 + 2)
        (cfg .start (QLbl.lst ListSite.rrules LPos.l1) b2
          ((fRLetters.enc t.2.1).reverse ++ ((fRStates.enc t.1).reverse ++ o))
          (loc ix sk 0 0 0))
        (cfg .start (QLbl.lst ListSite.rrules LPos.loop) v.2
          ((encNum v.1).reverse ++
            ((fRLetters.enc t.2.1).reverse ++ ((fRStates.enc t.1).reverse ++ o)))
          (loc ix sk 0 v.1 0)) := by
      rw [hb2]
      have h' := numCtr_run (M := tabProgram) (L1 := QLbl.lst ListSite.rrules LPos.l1)
        (L2 := QLbl.lst ListSite.rrules LPos.l2) (cont := QLbl.lst ListSite.rrules LPos.loop)
        (d := Ctr.c0) rfl rfl v.1 v.2
        ((fRLetters.enc t.2.1).reverse ++ ((fRStates.enc t.1).reverse ++ o)) (loc ix sk 0 0 0)
      have hc : loc ix sk 0 0 0 Ctr.c0 = ([] : List Unit) := rfl
      rw [hc, show List.replicate v.1 () ++ ([] : List Unit)
        = List.replicate v.1 () from List.append_nil _, loc_c0] at h'
      exact h'
    refine ⟨fRStates.cost t.1 + fRLetters.cost t.2.1 + (2 * v.1 + 2),
      fRStates.enc t.1 ++ (fRLetters.enc t.2.1 ++ encNum v.1), v.2, b3, ?_, ?_, ?_, ?_, ?_⟩
    · have hc1 : fRStates.cost t.1 ≤ 2 * (fRStates.enc t.1).length := fRStates_valid.cost_le t.1
      have hc2 : fRLetters.cost t.2.1 ≤ 2 * (fRLetters.enc t.2.1).length :=
        fRLetters_valid.cost_le t.2.1
      have hl1 : bs.length = (fRStates.enc t.1).length + b1.length := by
        rw [hsound1, List.length_append]
      have hl2 : b1.length = (fRLetters.enc t.2.1).length + b2.length := by
        rw [hsound2, List.length_append]
      have hl3 : b2.length = 2 * v.1 + 2 + v.2.length := by
        rw [hb2, List.length_append, Grammar.length_encNum]
      omega
    · rw [hsound1, hsound2, hb2]
      simp only [List.append_assoc]
    · have hl1 : bs.length = (fRStates.enc t.1).length + b1.length := by
        rw [hsound1, List.length_append]
      have hl2 : b1.length = (fRLetters.enc t.2.1).length + b2.length := by
        rw [hsound2, List.length_append]
      have hl3 : b2.length = 2 * v.1 + 2 + v.2.length := by
        rw [hb2, List.length_append, Grammar.length_encNum]
      omega
    · rw [hlen]
      exact hs3
    · rw [hlen]
      have hchain := RunsTo.trans (RunsTo.trans hr1 hr2) hpref
      have hout : (encNum v.1).reverse ++
          ((fRLetters.enc t.2.1).reverse ++ ((fRStates.enc t.1).reverse ++ o))
          = (fRStates.enc t.1 ++ (fRLetters.enc t.2.1 ++ encNum v.1)).reverse ++ o := by
        simp only [List.reverse_append, List.append_assoc]
      rw [hout] at hchain
      exact hchain

/-! ## Skipping every item

When the round index has caught up with the subject list, every item is read plainly and the
loop ends: that is the round in which the machine accepts. -/

theorem skip_all (ix : Nat) :
    ∀ (as : List RuleTuple) (sk : Nat) (x y o : List Bool),
      decCountB fRRule.spec as.length x = some (as, y) →
      ∃ (j : Nat) (c : List Bool), j ≤ 3 * x.length + 3 * as.length + 2 ∧ x = c ++ y ∧
        RunsTo tabProgram j
          (cfg .start (QLbl.lst ListSite.rrules LPos.loop) x o
            (loc ix (sk + as.length) 0 as.length 0))
          (cfg .start (QLbl.val VPos.exh) y (c.reverse ++ o) (loc ix sk 0 0 0)) := by
  intro as
  induction as with
  | nil =>
    intro sk x y o hc
    simp only [List.length_nil] at hc
    rw [decCountB] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    refine ⟨1, [], by simp, by simp, ?_⟩
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := tabProgram)
      (QLbl.lst ListSite.rrules LPos.loop) (QLbl.val VPos.dsp) (QLbl.val VPos.exh) Ctr.c0 rfl
      .start x o (loc ix (sk + 0) 0 0 0) rfl
    simpa using RunsTo.one h
  | cons a as ih =>
    intro sk x y o hc
    have hlen : (a :: as).length = as.length + 1 := by simp
    rw [hlen, decCountB] at hc
    cases h1 : fRRule.spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB fRRule.spec as.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have hw1 : w.1 = a := hc.1.1
        have hw2 : w2.1 = as := hc.1.2
        have hy : w2.2 = y := hc.2
        have h1' : fRRule.spec x = some (a, w.2) := by rw [h1, ← hw1]
        have h2' : decCountB fRRule.spec as.length w.2 = some (as, y) := by
          rw [h2, ← hw2, ← hy]
        have hpop : RunsTo tabProgram 1
            (cfg .start (QLbl.lst ListSite.rrules LPos.loop) x o
              (loc ix (sk + (as.length + 1)) 0 (as.length + 1) 0))
            (cfg .start (QLbl.val VPos.dsp) x o
              (loc ix (sk + (as.length + 1)) 0 as.length 0)) := by
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons
            (M := tabProgram) (QLbl.lst ListSite.rrules LPos.loop) (QLbl.val VPos.dsp)
            (QLbl.val VPos.exh) Ctr.c0 rfl .start x o
            (loc ix (sk + (as.length + 1)) 0 (as.length + 1) 0) (List.replicate as.length ())
            (by rw [loc_c0_val]; exact List.replicate_succ ..)
          rw [loc_c0] at h
          exact RunsTo.one h
        have hdsp : RunsTo tabProgram 1
            (cfg .start (QLbl.val VPos.dsp) x o
              (loc ix (sk + (as.length + 1)) 0 as.length 0))
            (cfg .start (QLbl.num NumSite.rrs NPos.p1) x o
              (loc ix (sk + as.length) 0 as.length 0)) := by
          have hsk : sk + (as.length + 1) = (sk + as.length) + 1 := by omega
          rw [hsk]
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons
            (M := tabProgram) (QLbl.val VPos.dsp) (QLbl.num NumSite.rrs NPos.p1)
            (QLbl.val VPos.kn1) Ctr.skip rfl .start x o
            (loc ix ((sk + as.length) + 1) 0 as.length 0) (List.replicate (sk + as.length) ())
            (by rw [loc_skip_val]; exact List.replicate_succ ..)
          rw [loc_skip] at h
          exact RunsTo.one h
        have hrule := fRRule_valid.run a x w.2 o (loc ix (sk + as.length) 0 as.length 0) h1'
          (fun d hd => loc_uses ix (sk + as.length) 0 as.length 0 d hd)
        obtain ⟨j', c', hj', hsplit', hrun'⟩ :=
          ih sk w.2 y ((fRRule.enc a).reverse ++ o) h2'
        have hsound : x = fRRule.enc a ++ w.2 := fRRule_valid.sound a x w.2 h1'
        have hcost : fRRule.cost a ≤ 2 * (fRRule.enc a).length := fRRule_valid.cost_le a
        refine ⟨1 + 1 + fRRule.cost a + j', fRRule.enc a ++ c', ?_, ?_, ?_⟩
        · have hxlen : x.length = (fRRule.enc a).length + w.2.length := by
            rw [hsound, List.length_append]
          simp only [List.length_cons]
          omega
        · rw [hsound, hsplit', List.append_assoc]
        · have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) hrule) hrun'
          rw [List.reverse_append, List.append_assoc]
          exact hchain

/-! ## One round

The traversal locates the item, the scan decides it, and the round either advances the index
or rejects. -/

theorem countMatches_le (k : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat)) :
    countMatches k ss ≤ ss.length := by
  induction ss with
  | nil => simp [countMatches]
  | cons x xs ih =>
    rw [Silmaril.Proofs.Computability.Pds.Work.countMatches_cons]
    by_cases hx : x = k <;> simp [hx] <;> omega

/-- The configuration a round reaches once its item has been read and the table scanned: the
whole encoding is back on the output stack and the flag holds the matches. -/
theorem round_scan {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (ix : Nat) (r : RuleTuple) (hr : t.2.2.1[ix]? = some r) :
    ∃ (j : Nat), j ≤ (t.1.length + 1) * (10 * bs.length + 44) + (20 * bs.length + 20) ∧
      ix ≤ bs.length ∧ r.1 ≤ bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0))
        (cfg .start (QLbl.val VPos.rvd) [] bs.reverse
          (vfl ix (countMatches (Sum.inl r.1) t.1) r.1)) := by
  obtain ⟨jA, cA, x, y, hjA, hbsA, hrl, hdc, hrunA⟩ := passA_run h ix ix []
  obtain ⟨jL, cL, inp, hjL, hxL, hsrc, hrunL⟩ :=
    locate_run ix t.2.2.1 ix r x y (cA.reverse ++ []) hdc hr
  have hix : ix < t.2.2.1.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hr
    simp at hr
  have hxlen : x.length ≤ bs.length := by
    rw [hbsA, List.length_append]
    omega
  obtain ⟨r1, hdec0⟩ := Silmaril.Proofs.Computability.Pds.Integrate.states_decomp h
  have hst : (toQuery t).states = t.1 := rfl
  rw [hst] at hdec0
  have hsplit : ((cA ++ cL).reverse).reverse ++ inp = bs := by
    rw [List.reverse_reverse, hbsA, hxL, List.append_assoc]
  have hout : cL.reverse ++ (cA.reverse ++ ([] : List Bool)) = (cA ++ cL).reverse := by
    simp only [List.reverse_append, List.append_nil]
  rw [hout] at hrunL
  obtain ⟨jS, hjS, hrunS⟩ := table_scan_run (base := rsts ix 0 0) tabSite tabSite_ok
    (Sum.inl r.1) t.1 bs r1 inp ((cA ++ cL).reverse) hdec0 hsplit 0
  have hstlen : t.1.length ≤ bs.length := by
    have h1 := Silmaril.Proofs.Computability.Pds.Work.length_le_elemsBits t.1
    rw [hdec0]
    simp only [List.length_append]
    omega
  have hsb : scanBound (idxOf (Sum.inl r.1)) t.1 ≤ (t.1.length + 1) * (10 * bs.length + 44) := by
    refine Silmaril.Proofs.Computability.Pds.Work.scanBound_le _ bs.length (by
      show r.1 ≤ bs.length
      omega) t.1 ?_
    intro z hz
    have h1 := Silmaril.Proofs.Computability.Pds.Work.idx_le_elemsBits t.1 z hz
    rw [hdec0]
    simp only [List.length_append]
    omega
  refine ⟨jA + jL + jS, ?_, by omega, by omega, ?_⟩
  · omega
  · have hchain := RunsTo.trans (RunsTo.trans hrunA hrunL) hrunS
    rw [Nat.zero_add] at hchain
    exact hchain

theorem round_pass {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (ix : Nat) (r : RuleTuple) (hr : t.2.2.1[ix]? = some r)
    (hmem : (Sum.inl r.1 : Nat ⊕ Nat) ∈ t.1) :
    ∃ (j : Nat), j ≤ roundBound bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0))
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc (ix + 1) (ix + 1) 0 0 0)) := by
  obtain ⟨j0, hj0, hixle, hr1le, hrun0⟩ := round_scan h ix r hr
  have hstlen : t.1.length ≤ bs.length := by
    obtain ⟨r1, hdec0⟩ := Silmaril.Proofs.Computability.Pds.Integrate.states_decomp h
    have h1 := Silmaril.Proofs.Computability.Pds.Work.length_le_elemsBits (toQuery t).states
    rw [hdec0]
    simp only [List.length_append]
    show (toQuery t).states.length ≤ _
    omega
  obtain ⟨m, hm⟩ : ∃ m, countMatches (Sum.inl r.1) t.1 = m + 1 :=
    ⟨countMatches (Sum.inl r.1) t.1 - 1, by
      have := (Silmaril.Proofs.Computability.Pds.Work.countMatches_pos_iff
        (Sum.inl r.1) t.1).2 hmem
      omega⟩
  have hmle : m ≤ bs.length := by
    have h1 := countMatches_le (Sum.inl r.1) t.1
    omega
  rw [hm] at hrun0
  -- the verdict
  have hv1 : RunsTo tabProgram 1
      (cfg .start (QLbl.val VPos.rvd) [] bs.reverse (vfl ix (m + 1) r.1))
      (cfg .start (QLbl.val VPos.clrF) [] bs.reverse (vfl ix m r.1)) := by
    have h' := step_flagCont_cons (M := tabProgram) (QLbl.val VPos.rvd) (QLbl.val VPos.clrF)
      rfl .start [] bs.reverse (vfl ix (m + 1) r.1) (List.replicate m ())
      (by rw [vfl_flag_val]; exact List.replicate_succ ..)
    rw [vfl_flag] at h'
    exact RunsTo.one h'
  have hv2 : RunsTo tabProgram (m + 1)
      (cfg .start (QLbl.val VPos.clrF) [] bs.reverse (vfl ix m r.1))
      (cfg .start (QLbl.val VPos.clrK) [] bs.reverse (loc ix 0 0 0 r.1)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := tabProgram)
      (L := QLbl.val VPos.clrF) (cont := QLbl.val VPos.clrK) (d := Ctr.flag) rfl m .start []
      bs.reverse (vfl ix m r.1) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, vfl_flag] at h'
    exact h'
  have hv3 : RunsTo tabProgram (r.1 + 1)
      (cfg .start (QLbl.val VPos.clrK) [] bs.reverse (loc ix 0 0 0 r.1))
      (cfg .start (QLbl.val VPos.inc) [] bs.reverse (loc ix 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := tabProgram)
      (L := QLbl.val VPos.clrK) (cont := QLbl.val VPos.inc) (d := Ctr.key) rfl r.1 .start []
      bs.reverse (loc ix 0 0 0 r.1) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_key] at h'
    exact h'
  have hv4 : RunsTo tabProgram 1
      (cfg .start (QLbl.val VPos.inc) [] bs.reverse (loc ix 0 0 0 0))
      (cfg .start (QLbl.val VPos.rstA) [] bs.reverse (loc (ix + 1) 0 0 0 0)) := by
    have h' := step_push (M := tabProgram) (QLbl.val VPos.inc) (QLbl.val VPos.rstA)
      (d := Ctr.idx) rfl .start [] bs.reverse (loc ix 0 0 0 0)
    rw [show (() :: loc ix 0 0 0 0 Ctr.idx) = List.replicate (ix + 1) () from by
      rw [loc_idx_val]; exact (List.replicate_succ ..).symm, loc_idx] at h'
    exact RunsTo.one h'
  have hv5 : RunsTo tabProgram (bs.reverse.length + 1)
      (cfg .start (QLbl.val VPos.rstA) [] bs.reverse (loc (ix + 1) 0 0 0 0))
      (cfg .start (QLbl.val VPos.dupI) bs [] (loc (ix + 1) 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := tabProgram)
      (L := QLbl.val VPos.rstA) (cont := QLbl.val VPos.dupI) rfl bs.reverse .start []
      (loc (ix + 1) 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil] at h'
    exact h'
  have hv6 : RunsTo tabProgram (ix + 1 + 1)
      (cfg .start (QLbl.val VPos.dupI) bs [] (loc (ix + 1) 0 0 0 0))
      (cfg .start (QLbl.val VPos.cpI) bs [] (loc 0 (ix + 1) (ix + 1) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := tabProgram)
      (L := QLbl.val VPos.dupI) (cont := QLbl.val VPos.cpI) (src := Ctr.idx) (d₁ := Ctr.skip)
      (d₂ := Ctr.bk3) rfl (by decide) (by decide) (by decide) (ix + 1) .start bs []
      (loc (ix + 1) 0 0 0 0) rfl
    simp only [show loc (ix + 1) 0 0 0 0 Ctr.skip = ([] : List Unit) from rfl,
      show loc (ix + 1) 0 0 0 0 Ctr.bk3 = ([] : List Unit) from rfl, List.append_nil] at h'
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_idx, loc_skip, loc_bk3] at h'
    exact h'
  have hv7 : RunsTo tabProgram (ix + 1 + 1)
      (cfg .start (QLbl.val VPos.cpI) bs [] (loc 0 (ix + 1) (ix + 1) 0 0))
      (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc (ix + 1) (ix + 1) 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := tabProgram)
      (L := QLbl.val VPos.cpI) (cont := QLbl.lst ListSite.rstates LPos.l1) (src := Ctr.bk3)
      (dst := Ctr.idx) rfl (by decide) (ix + 1) .start bs [] (loc 0 (ix + 1) (ix + 1) 0 0) rfl
    simp only [show loc 0 (ix + 1) (ix + 1) 0 0 Ctr.idx = ([] : List Unit) from rfl,
      List.append_nil] at h'
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_bk3, loc_idx] at h'
    exact h'
  refine ⟨j0 + 1 + (m + 1) + (r.1 + 1) + 1 + (bs.reverse.length + 1) + (ix + 1 + 1) +
    (ix + 1 + 1), ?_, ?_⟩
  · rw [roundBound, List.length_reverse]
    have hmul : (t.1.length + 1) * (10 * bs.length + 44)
        ≤ (bs.length + 1) * (10 * bs.length + 44) := Nat.mul_le_mul_right _ (by omega)
    omega
  · exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      (RunsTo.trans (RunsTo.trans hrun0 hv1) hv2) hv3) hv4) hv5) hv6) hv7

theorem round_fail {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (ix : Nat) (r : RuleTuple) (hr : t.2.2.1[ix]? = some r)
    (hmem : (Sum.inl r.1 : Nat ⊕ Nat) ∉ t.1) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ roundBound bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0)) c ∧
      Halted tabProgram c ∧ accepts c = false := by
  obtain ⟨j0, hj0, hixle, hr1le, hrun0⟩ := round_scan h ix r hr
  have hcm : countMatches (Sum.inl r.1) t.1 = 0 := by
    by_contra hne
    exact hmem ((Silmaril.Proofs.Computability.Pds.Work.countMatches_pos_iff
      (Sum.inl r.1) t.1).1 (by omega))
  rw [hcm] at hrun0
  have hstlen : t.1.length ≤ bs.length := by
    obtain ⟨r1, hdec0⟩ := Silmaril.Proofs.Computability.Pds.Integrate.states_decomp h
    have h1 := Silmaril.Proofs.Computability.Pds.Work.length_le_elemsBits (toQuery t).states
    rw [hdec0]
    simp only [List.length_append]
    show (toQuery t).states.length ≤ _
    omega
  refine ⟨j0 + 1, hlt .reject [] bs.reverse (vfl ix 0 r.1), ?_,
    RunsTo.trans hrun0 (RunsTo.one (step_flagCont_nil (M := tabProgram) (QLbl.val VPos.rvd)
      (QLbl.val VPos.clrF) rfl .start [] bs.reverse (vfl ix 0 r.1) rfl)),
    Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_⟩
  · rw [roundBound]
    have hmul : (t.1.length + 1) * (10 * bs.length + 44)
        ≤ (bs.length + 1) * (10 * bs.length + 44) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]
    simp

/-- **The last round**: the index has caught up with the subject list, every item is read
plainly, and the machine accepts with the whole encoding reversed on the output stack. -/
theorem round_exh {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) (ix : Nat)
    (hix : t.2.2.1.length ≤ ix) :
    ∃ (j : Nat) (cs : Ctr → List Unit), j ≤ roundBound bs.length ∧
      RunsTo tabProgram j
        (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0))
        (hlt .accept [] bs.reverse cs) := by
  obtain ⟨jA, cA, x, y, hjA, hbsA, hrl, hdc, hrunA⟩ := passA_run h ix ix []
  have hcs : loc ix ix 0 t.2.2.1.length 0
      = loc ix ((ix - t.2.2.1.length) + t.2.2.1.length) 0 t.2.2.1.length 0 := by
    rw [show (ix - t.2.2.1.length) + t.2.2.1.length = ix from by omega]
  rw [hcs] at hrunA
  obtain ⟨jK, cK, hjK, hxK, hrunK⟩ :=
    skip_all ix t.2.2.1 (ix - t.2.2.1.length) x y (cA.reverse ++ []) hdc
  have hbs : bs = (cA ++ cK) ++ y := by rw [hbsA, hxK, List.append_assoc]
  have hshift : RunsTo tabProgram (y.length + 1)
      (cfg .start (QLbl.val VPos.exh) y (cK.reverse ++ (cA.reverse ++ []))
        (loc ix (ix - t.2.2.1.length) 0 0 0))
      (cfg .start (QLbl.val VPos.acc) [] bs.reverse (loc ix (ix - t.2.2.1.length) 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := tabProgram)
      (L := QLbl.val VPos.exh) (cont := QLbl.val VPos.acc) rfl y .start
      (cK.reverse ++ (cA.reverse ++ [])) (loc ix (ix - t.2.2.1.length) 0 0 0)
    rw [show y.reverse ++ (cK.reverse ++ (cA.reverse ++ ([] : List Bool))) = bs.reverse from by
      rw [hbs]; simp only [List.reverse_append, List.append_assoc, List.append_nil]] at h'
    exact h'
  have hacc : RunsTo tabProgram 1
      (cfg .start (QLbl.val VPos.acc) [] bs.reverse (loc ix (ix - t.2.2.1.length) 0 0 0))
      (hlt .accept [] bs.reverse (loc ix (ix - t.2.2.1.length) 0 0 0)) :=
    RunsTo.one (step_accept (M := tabProgram) (QLbl.val VPos.acc) rfl .start [] bs.reverse
      (loc ix (ix - t.2.2.1.length) 0 0 0))
  have hylen : y.length ≤ bs.length := by
    rw [hbs]
    simp only [List.length_append]
    omega
  have hxlen : x.length ≤ bs.length := by
    rw [hbsA, List.length_append]
    omega
  refine ⟨jA + jK + (y.length + 1) + 1, loc ix (ix - t.2.2.1.length) 0 0 0, ?_, ?_⟩
  · rw [roundBound]
    omega
  · exact RunsTo.trans (RunsTo.trans (RunsTo.trans hrunA hrunK) hshift) hacc

/-! ## The rounds

One induction on the rounds left to run: each either advances the index or rejects, and when
the index has caught up the machine accepts. -/

theorem rounds_run {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∀ (n ix : Nat), t.2.2.1.length ≤ ix + n →
      ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ (n + 1) * roundBound bs.length ∧
        runSteps tabProgram j
            (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc ix ix 0 0 0)) = some c ∧
          Halted tabProgram c ∧
          (accepts c = true ↔
            (t.2.2.1.drop ix).all (fun r => decide ((Sum.inl r.1 : Nat ⊕ Nat) ∈ t.1)) = true) ∧
          (accepts c = true → ∃ cs : Ctr → List Unit, c = hlt .accept [] bs.reverse cs) := by
  intro n
  induction n with
  | zero =>
    intro ix hn
    obtain ⟨j, cs, hj, hrun⟩ := round_exh h ix (by omega)
    refine ⟨j, hlt .accept [] bs.reverse cs, by omega, hrun,
      Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_, fun _ => ⟨cs, rfl⟩⟩
    rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt,
      List.drop_eq_nil_of_le (by omega)]
    simp
  | succ n ih =>
    intro ix hn
    by_cases hin : ix < t.2.2.1.length
    · have hr : t.2.2.1[ix]? = some t.2.2.1[ix] := List.getElem?_eq_getElem hin
      have hdrop : t.2.2.1.drop ix = t.2.2.1[ix] :: t.2.2.1.drop (ix + 1) :=
        List.drop_eq_getElem_cons hin
      by_cases hmem : (Sum.inl (t.2.2.1[ix]).1 : Nat ⊕ Nat) ∈ t.1
      · obtain ⟨j1, hj1, hrun1⟩ := round_pass h ix _ hr hmem
        obtain ⟨j2, c, hj2, hrun2, hhalt, hiff, hfmt⟩ := ih (ix + 1) (by omega)
        refine ⟨j1 + j2, c, ?_, RunsTo.trans hrun1 hrun2, hhalt, ?_, hfmt⟩
        · have hmul : (n + 1 + 1) * roundBound bs.length
              = (n + 1) * roundBound bs.length + roundBound bs.length := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · rw [hdrop, List.all_cons,
            show (decide ((Sum.inl (t.2.2.1[ix]).1 : Nat ⊕ Nat) ∈ t.1)) = true from
              decide_eq_true hmem, Bool.true_and]
          exact hiff
      · obtain ⟨j1, c, hj1, hrun1, hhalt, hacc⟩ := round_fail h ix _ hr hmem
        refine ⟨j1, c, ?_, hrun1, hhalt, ?_, fun hx => absurd hx (by rw [hacc]; simp)⟩
        · have hmul : (n + 1 + 1) * roundBound bs.length
              = (n + 1) * roundBound bs.length + roundBound bs.length := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · rw [hacc, hdrop, List.all_cons,
            show (decide ((Sum.inl (t.2.2.1[ix]).1 : Nat ⊕ Nat) ∈ t.1)) = false from
              decide_eq_false hmem, Bool.false_and]
    · obtain ⟨j, cs, hj, hrun⟩ := round_exh h ix (by omega)
      refine ⟨j, hlt .accept [] bs.reverse cs, ?_, hrun,
        Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_, fun _ => ⟨cs, rfl⟩⟩
      · have hmul : (n + 1 + 1) * roundBound bs.length
            = (n + 1) * roundBound bs.length + roundBound bs.length := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt,
          List.drop_eq_nil_of_le (by omega)]
        simp

/-! ## The decision -/

/-- The first round is set up at the decoder's finish: the encoding is restored and the round
index starts at zero. -/
theorem enter_rounds {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    RunsTo tabProgram (costQueryB t + 1 + (bs.length + 1) + 1 + 1)
      (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc 0 0 0 0 0)) := by
  have hdec := Grammar.queryReader_hook readsQuery_tab h
  have hdone : RunsTo tabProgram 1 (cfg .start QLbl.done [] bs.reverse noCtr)
      (cfg .start (QLbl.val VPos.rstA) [] bs.reverse noCtr) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Work.step_inputDone_nil (M := tabProgram)
      QLbl.done (QLbl.val VPos.rstA) rfl .start bs.reverse noCtr)
  have hrst : RunsTo tabProgram (bs.length + 1)
      (cfg .start (QLbl.val VPos.rstA) [] bs.reverse noCtr)
      (cfg .start (QLbl.val VPos.dupI) bs [] noCtr) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := tabProgram)
      (L := QLbl.val VPos.rstA) (cont := QLbl.val VPos.dupI) rfl bs.reverse .start [] noCtr
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  have hdup : RunsTo tabProgram 1
      (cfg .start (QLbl.val VPos.dupI) bs [] (loc 0 0 0 0 0))
      (cfg .start (QLbl.val VPos.cpI) bs [] (loc 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := tabProgram)
      (L := QLbl.val VPos.dupI) (cont := QLbl.val VPos.cpI) (src := Ctr.idx) (d₁ := Ctr.skip)
      (d₂ := Ctr.bk3) rfl (by decide) (by decide) (by decide) 0 .start bs []
      (loc 0 0 0 0 0) rfl
    simp only [List.replicate_zero, List.nil_append,
      show loc 0 0 0 0 0 Ctr.skip = ([] : List Unit) from rfl,
      show loc 0 0 0 0 0 Ctr.bk3 = ([] : List Unit) from rfl] at h'
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_idx, loc_skip, loc_bk3] at h'
    simpa using h'
  have hcp : RunsTo tabProgram 1
      (cfg .start (QLbl.val VPos.cpI) bs [] (loc 0 0 0 0 0))
      (cfg .start (QLbl.lst ListSite.rstates LPos.l1) bs [] (loc 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := tabProgram)
      (L := QLbl.val VPos.cpI) (cont := QLbl.lst ListSite.rstates LPos.l1) (src := Ctr.bk3)
      (dst := Ctr.idx) rfl (by decide) 0 .start bs [] (loc 0 0 0 0 0) rfl
    simp only [List.replicate_zero, List.nil_append,
      show loc 0 0 0 0 0 Ctr.idx = ([] : List Unit) from rfl] at h'
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_bk3, loc_idx] at h'
    simpa using h'
  rw [← loc_noCtr] at hdec hdone hrst ⊢
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hdec hdone) hrst) hdup) hcp

/-- **The machine decides the rules-source conjunct of a complete query encoding.** On every
bit string it halts within `tabBound |bits|` transitions — cubic in the input length — and
accepts **iff** the bits are a complete query encoding every one of whose rules has a declared
source state. -/
theorem tabReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ tabBound bs.length ∧
      runSteps tabProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
          = some c ∧
        Halted tabProgram c ∧ (accepts c = true ↔ tabLang bs = true) ∧
        (accepts c = true → ∃ cs : Ctr → List Unit, c = hlt .accept [] bs.reverse cs) := by
  have hrb : 10 * bs.length + 20 ≤ tabBound bs.length := by
    rw [tabBound]
    omega
  cases hq : specQuery bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
      (Grammar.fQuery_valid_of readsQuery_tab).rej bs [] noCtr hq (fun _ _ => rfl)
    refine ⟨j, hlt .reject bs' o' cs', by omega, hrun,
      Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_,
      fun hx => absurd hx (by
        rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp)⟩
    rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt, tabLang, hq]
    simp
  | some u =>
    obtain ⟨t, rest⟩ := u
    cases rest with
    | cons b rest =>
      have hrun1 := (Grammar.fQuery_valid_of readsQuery_tab).run t bs (b :: rest) [] noCtr hq
        (fun _ _ => rfl)
      have hcost : costQueryB t ≤ 2 * bs.length := by
        have h1 := (Grammar.fQuery_valid_of readsQuery_tab).cost_le t
        have h2 := (Grammar.fQuery_valid_of readsQuery_tab).sound t bs (b :: rest) hq
        rw [show fQuery.enc = encQueryB from rfl] at h1 h2
        have h3 : bs.length = (encQueryB t).length + (b :: rest).length := by
          rw [h2, List.length_append]
        rw [show fQuery.cost = costQueryB from rfl] at h1
        omega
      refine ⟨costQueryB t + 1, hlt .reject rest ((encQueryB t).reverse ++ []) noCtr,
        by omega, RunsTo.trans hrun1 (RunsTo.one
          (Silmaril.Proofs.Computability.Pds.Work.step_inputDone_cons (M := tabProgram)
            QLbl.done (QLbl.val VPos.rstA) rfl .start b rest
            ((fQuery.enc t).reverse ++ []) noCtr)),
        Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_,
        fun hx => absurd hx (by
          rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp)⟩
      rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt, tabLang, hq]
      simp
    | nil =>
      have hcost : costQueryB t ≤ 2 * bs.length := by
        have h1 := (Grammar.fQuery_valid_of readsQuery_tab).cost_le t
        have h2 := (Grammar.fQuery_valid_of readsQuery_tab).sound t bs [] hq
        rw [show fQuery.enc = encQueryB from rfl] at h1 h2
        rw [show fQuery.cost = costQueryB from rfl] at h1
        have h3 : bs.length = (encQueryB t).length := by
          rw [h2, List.length_append]
          simp
        omega
      obtain ⟨jA, cA, x, y, hjA, hbsA, hrl, hdc, hrunA⟩ := passA_run hq 0 0 []
      obtain ⟨j2, c, hj2, hrun2, hhalt, hiff, hfmt⟩ := rounds_run hq t.2.2.1.length 0 (by omega)
      refine ⟨costQueryB t + 1 + (bs.length + 1) + 1 + 1 + j2, c, ?_,
        RunsTo.trans (enter_rounds hq) hrun2, hhalt, ?_, hfmt⟩
      · have hmul : (t.2.2.1.length + 1) * roundBound bs.length
            ≤ (bs.length + 2) * roundBound bs.length := Nat.mul_le_mul_right _ (by omega)
        rw [tabBound]
        omega
      · rw [hiff]
        simp only [tabLang, hq, tupleScoped, List.drop_zero]

/-- The machine's initial configuration is `Turing.initList`'s. `tabReader` and
`Grammar.queryReader` differ only in their program, and `initList` does not read that, so this
is the decoder's own lemma. -/
theorem tabReader_initList (bs : List Bool) :
    Turing.initList tabReader bs = cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr :=
  Silmaril.Proofs.Computability.Pds.Grammar.queryReader_initList bs

/-! ## The conjunct, at the source level

What the machine decides, named in the terms [the encoded checker](../../../Computability/Pds/Checker/Defs.lean)
and `Encode.Query.wellFormed` use. -/

/-- The conjunct on the tuple is the conjunct on the query it denotes. -/
theorem tupleScoped_eq (t : QueryTuple) : tupleScoped t = rulesScoped (toQuery t) := by
  rw [tupleScoped, rulesScoped]
  show _ = (t.2.2.1.map toRule).all _
  rw [List.all_map]
  rfl

/-- **The machine's language, in source terms.** -/
theorem tabLang_iff (bs : List Bool) :
    tabLang bs = true ↔
      ∃ t : QueryTuple, specQuery bs = some (t, []) ∧ rulesScoped (toQuery t) = true := by
  constructor
  · intro hb
    cases hq : specQuery bs with
    | none => simp only [tabLang, hq] at hb; simp at hb
    | some u =>
      obtain ⟨t, rest⟩ := u
      cases rest with
      | cons b r => simp only [tabLang, hq] at hb; simp at hb
      | nil =>
        simp only [tabLang, hq] at hb
        exact ⟨t, rfl, by rw [← tupleScoped_eq]; exact hb⟩
  · intro ⟨t, hq, hsc⟩
    simp only [tabLang, hq]
    rw [tupleScoped_eq]
    exact hsc

/-- **On coded token strings the machine's language is a condition on the decoded query.** -/
theorem tabLang_tokensBits (ts : List Tok) :
    tabLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ rulesScoped q = true := by
  constructor
  · intro hb
    obtain ⟨t, hq, hsc⟩ := (tabLang_iff _).1 hb
    exact ⟨toQuery t, (Grammar.specQuery_decQuery ts (toQuery t)).1 ⟨t, hq, rfl⟩, hsc⟩
  · intro ⟨q, hq, hsc⟩
    obtain ⟨t, ht, htq⟩ := (Grammar.specQuery_decQuery ts q).2 hq
    exact (tabLang_iff _).2 ⟨t, ht, by rw [htq]; exact hsc⟩

/-- **Every valid query satisfies the conjunct**: it is the first factor of
`Checker.ruleOk`. -/
theorem rulesScoped_of_valid {q : Query} (h : Checker.valid q = true) : rulesScoped q = true := by
  rw [rulesScoped, List.all_eq_true]
  intro r hr
  exact decide_eq_true (Checker.valid_rule h r hr).1.1

/-- **And so does every well-formed query**: it is the first factor of
`Encode.Query.wellFormed`'s rules clause. -/
theorem rulesScoped_of_wellFormed {q : Query} (h : Query.wellFormed q = true) :
    rulesScoped q = true := by
  rw [Query.wellFormed, Bool.and_eq_true, Bool.and_eq_true] at h
  rw [rulesScoped, List.all_eq_true]
  intro r hr
  have h2 := (List.all_eq_true.1 h.2) r hr
  rw [Bool.and_eq_true] at h2
  exact h2.1

end Silmaril.Proofs.Computability.Pds.Table
