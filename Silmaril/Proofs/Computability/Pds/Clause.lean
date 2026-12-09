module

public import Silmaril.Computability.Pds.Clause.Defs
public import Silmaril.Proofs.Computability.Pds.Table

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Clause

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Grammar (upd_inp upd_ctr ctr_eq_self numCtr_run)
open Silmaril.Proofs.Computability.Pds.Table (loc_c0 loc_c0_val loc_key loc_skip loc_skip_val
  loc_idx loc_idx_val loc_bk3 loc_noCtr locI_loc locI_c0 locI_c1 loc_c1 locI_skip locI_key
  locI_c0_val locI_c1_val locI_skip_val locT_c0 locT_c1 locT_key locT_keyTag locTI_c0 locTI_c1
  locTI_key locTI_keyTag locTI_skip locTI_locI locTI_locT locTI_c1_val locTI_skip_val)
open Turing

variable {L : Nat}

/-! ## The machine reads the query

Only the finish and the reserved `sw` labels differ from `queryProgram`, so every field of the
decoder — and of the traversals the sweeps re-run — is the compiler's own. -/

theorem readsQuery_cl : ReadsQuery clProgram := by
  intro l hl
  cases l with
  | num i p => rfl
  | tag i p => rfl
  | lst i p => rfl
  | done => simp [ctrlLbl] at hl
  | val v => simp [ctrlLbl] at hl
  | sw s v => simp [ctrlLbl] at hl

/-! ## The traversals' fields are valid -/

theorem fState_valid (s : Sweep) : Valid clProgram (fState s) :=
  fStateAt_valid readsQuery_cl (.st' s .st) (.sn' s .sn) rfl

theorem fStates_valid (s : Sweep) : Valid clProgram (fStates s) :=
  fListAt_valid readsQuery_cl (.ls' s .states) _ (fState_valid s) rfl rfl rfl

theorem fLetters_valid (s : Sweep) : Valid clProgram (fLetters s) :=
  fListAt_valid readsQuery_cl (.ls' s .letters) _ (fNumAt_valid readsQuery_cl (.sn' s .le))
    rfl rfl rfl

theorem fPush_valid (s : Sweep) : Valid clProgram (fPush s) :=
  fListAt_valid readsQuery_cl (.ls' s .push) _ (fNumAt_valid readsQuery_cl (.sn' s .pu))
    rfl rfl rfl

theorem fTarget_valid (s : Sweep) : Valid clProgram (fTarget s) :=
  prodF_valid (fNumAt (.sn' s .lc)) (fNumAt_valid readsQuery_cl (.sn' s .lc)) _
    (fPush_valid s) rfl

/-- The targets list is a compiled field on the first two sweeps; on the third its loop
**dispatches**, which is how a target becomes the item a round checks. -/
theorem fTargets_valid (s : Sweep) (hs : s ≠ .s3) : Valid clProgram (fTargets s) := by
  refine fListAt_valid readsQuery_cl (.ls' s .targets) _ (fTarget_valid s) ?_ rfl ?_
  · cases s with
    | s3 => exact absurd rfl hs
    | _ => rfl
  · cases s with
    | s3 => exact absurd rfl hs
    | _ => rfl

theorem fRule_valid (s : Sweep) (hs : s ≠ .s3) : Valid clProgram (fRule s) :=
  prodF_valid (fNumAt (.sn' s .rs)) (fNumAt_valid readsQuery_cl (.sn' s .rs)) _
    (prodF_valid (fNumAt (.sn' s .rp)) (fNumAt_valid readsQuery_cl (.sn' s .rp)) _
      (fTargets_valid s hs) rfl) rfl

theorem fPState_valid (s : Sweep) : Valid clProgram (fPState s) :=
  fStateAt_valid readsQuery_cl (.st' s .pst) (.sn' s .psn) rfl

theorem fPStates_valid (s : Sweep) : Valid clProgram (fPStates s) :=
  fListAt_valid readsQuery_cl (.ls' s .pstates) _ (fPState_valid s) rfl rfl rfl

/-- The rules list is a compiled field on the sweeps that skip it wholesale — the edge
sweeps. -/
theorem fRules_valid (s : Sweep) (hs : s ≠ .s1) (hs2 : s ≠ .s2) (hs3 : s ≠ .s3) :
    Valid clProgram (fRules s) := by
  refine fListAt_valid readsQuery_cl (.ls' s .rules) _ (fRule_valid s hs3) ?_ ?_ rfl
  · cases s with
    | s1 => exact absurd rfl hs
    | s2 => exact absurd rfl hs2
    | _ => rfl
  · cases s with
    | s1 => exact absurd rfl hs
    | s2 => exact absurd rfl hs2
    | s3 => exact absurd rfl hs3
    | _ => rfl

theorem fESource_valid (s : Sweep) : Valid clProgram (fESource s) :=
  fStateAt_valid readsQuery_cl (.st' s .es) (.sn' s .en) rfl

theorem fEOb_valid (s : Sweep) : Valid clProgram (fEOb s) :=
  fStateAt_valid readsQuery_cl (.st' s .ets) (.sn' s .etn) rfl

/-- An edge's obligation list is a compiled field except on the sweep that **dispatches**
inside it. -/
theorem fEObs_valid (s : Sweep) (hs : s ≠ .s6) : Valid clProgram (fEObs s) := by
  refine fListAt_valid readsQuery_cl (.ls' s .etargets) _ (fEOb_valid s) ?_ rfl rfl
  cases s with
  | s6 => exact absurd rfl hs
  | _ => rfl

/-- And so is a whole edge. -/
theorem fEdge_valid (s : Sweep) (hs : s ≠ .s6) : Valid clProgram (fEdge s) :=
  prodF_valid (fESource s) (fESource_valid s) _
    (prodF_valid (fNumAt (.sn' s .ew)) (fNumAt_valid readsQuery_cl (.sn' s .ew)) _
      (fEObs_valid s hs) rfl) rfl

/-- The traversals read exactly what the decoder's own fields do. -/
theorem fRule_spec (s : Sweep) : (fRule s).spec = fQRule.spec := rfl

/-- And encode what they do. -/
theorem fRule_enc (s : Sweep) : (fRule s).enc = fQRule.enc := rfl

theorem fStates_spec (s : Sweep) : (fStates s).spec = fQStates.spec := rfl

theorem fLetters_spec (s : Sweep) : (fLetters s).spec = fQLetters.spec := rfl

theorem fPStates_spec (s : Sweep) : (fPStates s).spec = fQStates.spec := rfl

theorem fEdge_spec (s : Sweep) : (fEdge s).spec = fQEdge.spec := rfl

theorem fRules_spec (s : Sweep) : (fRules s).spec = fQRules.spec := rfl

/-! ## The scans and the sweeps' bookkeeping -/

theorem cmpState_ok (s : Sweep) (hs : s ≠ .s2) (hs5 : s ≠ .s5) (hs16 : s ≠ .s16) :
    CmpOk clProgram (cmpState s) where
  hloop := by
    cases s with
    | s2 => exact absurd rfl hs
    | s5 => exact absurd rfl hs5
    | s16 => exact absurd rfl hs16
    | _ => rfl
  hdupK := by cases s <;> rfl
  hdupKT := by cases s <;> rfl
  hrstK := by cases s <;> rfl
  hrstKT := by cases s <;> rfl
  heqI := by cases s <;> rfl
  heqT := by cases s <;> rfl
  hsetF := by cases s <;> rfl
  hclrI := by cases s <;> rfl
  hclrA := by cases s <;> rfl
  hclrIT := by cases s <;> rfl
  hclrAT := by cases s <;> rfl

theorem cmpNum_ok (s : Sweep) (hs : s = .s2 ∨ s = .s5 ∨ s = .s16) :
    CmpOk clProgram (cmpNum s) where
  hloop := by rcases hs with h | h | h <;> rw [h] <;> rfl
  hdupK := by cases s <;> rfl
  hdupKT := by cases s <;> rfl
  hrstK := by cases s <;> rfl
  hrstKT := by cases s <;> rfl
  heqI := by cases s <;> rfl
  heqT := by cases s <;> rfl
  hsetF := by cases s <;> rfl
  hclrI := by cases s <;> rfl
  hclrA := by cases s <;> rfl
  hclrIT := by cases s <;> rfl
  hclrAT := by cases s <;> rfl

/-- The declared-states table, for a sweep that scans it. -/
theorem tblStates_ok (s : Sweep)
    (hs : s = .s1 ∨ s = .s3 ∨ s = .s4 ∨ s = .s6 ∨ s = .s17 ∨ s = .s18) :
    TblGenOk clProgram (tblStates s) encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf where
  hpark := by rcases hs with h | h | h | h | h | h <;> rw [h] <;> rfl
  hrst2 := by rcases hs with h | h | h | h | h | h <;> rw [h] <;> rfl
  htl1 := by rcases hs with h | h | h | h | h | h <;> rw [h] <;> rfl
  htl2 := by rcases hs with h | h | h | h | h | h <;> rw [h] <;> rfl
  hcmp := cmpState_ok s (by rcases hs with h | h | h | h | h | h <;> rw [h] <;> decide)
    (by rcases hs with h | h | h | h | h | h <;> rw [h] <;> decide)
    (by rcases hs with h | h | h | h | h | h <;> rw [h] <;> decide)
  hitem := by
    rcases hs with h | h | h | h | h | h <;> rw [h] <;>
      exact Work.itemOk_stateAt (M := clProgram) rfl rfl rfl rfl
  hfin := by rcases hs with h | h | h | h | h | h <;> rw [h] <;> rfl

/-- The alphabet table, with the states field as its prelude — the second and fifth sweeps. -/
theorem tblLettersAt_ok (s : Sweep) (hs : s = .s2 ∨ s = .s5) :
    TblGenOk clProgram (tblLettersAt s) encNum (fun n => 2 * n + 2) id (fun _ => 0) where
  hpark := by cases s <;> rfl
  hrst2 := by rcases hs with h | h <;> rw [h] <;> rfl
  htl1 := by cases s <;> rfl
  htl2 := by cases s <;> rfl
  hcmp := by
    rcases hs with h | h
    · rw [h]; exact cmpNum_ok .s2 (Or.inl rfl)
    · rw [h]; exact cmpNum_ok .s5 (Or.inr (Or.inl rfl))
  hitem := by rcases hs with h | h <;> rw [h] <;> exact Work.itemOk_num (M := clProgram) rfl rfl
  hfin := by cases s <;> rfl

theorem tblLetters_ok :
    TblGenOk clProgram tblLetters encNum (fun n => 2 * n + 2) id (fun _ => 0) :=
  tblLettersAt_ok .s2 (Or.inl rfl)

theorem tblLetters5_ok :
    TblGenOk clProgram tblLetters5 encNum (fun n => 2 * n + 2) id (fun _ => 0) :=
  tblLettersAt_ok .s5 (Or.inr rfl)

theorem sw1_ok : SwOk clProgram sw1 where
  hcont := rfl
  hclrK := rfl
  hclrKT := rfl
  hinc := rfl
  hrstA := rfl
  hdupI := rfl
  hcpI := rfl
  hexh := rfl
  hxclr := rfl
  hxrst := rfl

theorem sw2_ok : SwOk clProgram sw2 where
  hcont := rfl
  hclrK := rfl
  hclrKT := rfl
  hinc := rfl
  hrstA := rfl
  hdupI := rfl
  hcpI := rfl
  hexh := rfl
  hxclr := rfl
  hxrst := rfl

theorem sw3_ok : SwOk clProgram sw3 where
  hcont := rfl
  hclrK := rfl
  hclrKT := rfl
  hinc := rfl
  hrstA := rfl
  hdupI := rfl
  hcpI := rfl
  hexh := rfl
  hxclr := rfl
  hxrst := rfl

theorem sw4_ok : SwOk clProgram sw4 where
  hcont := rfl
  hclrK := rfl
  hclrKT := rfl
  hinc := rfl
  hrstA := rfl
  hdupI := rfl
  hcpI := rfl
  hexh := rfl
  hxclr := rfl
  hxrst := rfl

theorem sw5_ok : SwOk clProgram sw5 where
  hcont := rfl
  hclrK := rfl
  hclrKT := rfl
  hinc := rfl
  hrstA := rfl
  hdupI := rfl
  hcpI := rfl
  hexh := rfl
  hxclr := rfl
  hxrst := rfl

theorem sw6_ok : SwOk clProgram sw6 where
  hcont := rfl
  hclrK := rfl
  hclrKT := rfl
  hinc := rfl
  hrstA := rfl
  hdupI := rfl
  hcpI := rfl
  hexh := rfl
  hxclr := rfl
  hxrst := rfl

/-! ## The counters the traversals need clear -/

theorem loc_uses_states (s : Sweep) (i sk bk key : Nat) (d : Ctr)
    (hd : (fStates s).uses d = true) : loc i sk bk 0 key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, rstsI, Clause.fStates, Clause.fState, fListAt, fStateAt, fNumAt, tagF, listF,
      unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem loc_uses_letters (s : Sweep) (i sk bk key : Nat) (d : Ctr)
    (hd : (fLetters s).uses d = true) : loc i sk bk 0 key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, rstsI, Clause.fLetters, fListAt, fNumAt, listF, unaryF, usesAdd, usesNone,
      lstCtr]

theorem loc_uses_pstates (s : Sweep) (i sk bk key : Nat) (d : Ctr)
    (hd : (fPStates s).uses d = true) : loc i sk bk 0 key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, rstsI, Clause.fPStates, Clause.fPState, fListAt, fStateAt, fNumAt, tagF, listF,
      unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem locT_uses_pstates (s : Sweep) (i sk bk key tag : Nat) (d : Ctr)
    (hd : (fPStates s).uses d = true) : locT i sk bk 0 key tag d = [] := by
  revert hd
  cases d <;>
    simp [locT, wst, rsts, rstsI, Clause.fPStates, Clause.fPState, fListAt, fStateAt, fNumAt,
      tagF, listF, unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem loc_uses_rule (s : Sweep) (i sk bk rem key : Nat) (d : Ctr)
    (hd : (fRule s).uses d = true) : loc i sk bk rem key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, rstsI, Clause.fRule, Clause.fTargets, Clause.fTarget, fListAt, fNumAt, prodF, listF,
      unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem loc_uses_target (s : Sweep) (i sk bk rem key : Nat) (d : Ctr)
    (hd : (fTarget s).uses d = true) : loc i sk bk rem key d = [] := by
  revert hd
  cases d <;>
    simp [loc, locT, wst, rsts, rstsI, Clause.fTarget, fListAt, fNumAt, prodF, listF, unaryF, usesOr,
      usesAdd, usesNone, lstCtr]

/-! ## A sweep's traversal prefix

The declared states and letters are re-read with the compiler's own fields and the rule count
is loaded, so the subject list's loop is entered with the rules on the input stack. -/

theorem clPassA (s : Sweep) {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) (i sk : Nat) (o : List Bool) :
    ∃ (j : Nat) (c x y : List Bool),
      j ≤ 4 * bs.length + 2 ∧ bs = c ++ x ∧ t.2.2.1.length ≤ bs.length ∧
      decCountB (fRule s).spec t.2.2.1.length x = some (t.2.2.1, y) ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs o (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .rules) LPos.loop) x (c.reverse ++ o)
          (loc i sk 0 t.2.2.1.length 0)) := by
  obtain ⟨b1, b2, b3, hs1, hs2, hs3⟩ := Table.query_fields h
  have hsound1 : bs = (fStates s).enc t.1 ++ b1 := (fStates_valid s).sound t.1 bs b1 hs1
  have hsound2 : b1 = (fLetters s).enc t.2.1 ++ b2 := (fLetters_valid s).sound t.2.1 b1 b2 hs2
  have hr1 := (fStates_valid s).run t.1 bs b1 o (loc i sk 0 0 0) hs1
    (fun d hd => loc_uses_states s i sk 0 0 d hd)
  have hr2 := (fLetters_valid s).run t.2.1 b1 b2 (((fStates s).enc t.1).reverse ++ o)
    (loc i sk 0 0 0) hs2 (fun d hd => loc_uses_letters s i sk 0 0 d hd)
  rw [show fQRules.spec = decListB fQRule.spec from rfl, decListB] at hs3
  cases hn : Stage.decNatBits b2 with
  | none => simp [hn] at hs3
  | some v =>
    simp only [hn] at hs3
    have hlen : t.2.2.1.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length fQRule.spec v.1 v.2 _ _ hs3
    have hb2 : b2 = encNum v.1 ++ v.2 := Grammar.specNum_sound b2 v.1 v.2 hn
    have hpref : RunsTo clProgram (2 * v.1 + 2)
        (cfg .start (QLbl.lst (.ls' s .rules) LPos.l1) b2
          (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o))
          (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .rules) LPos.loop) v.2
          ((encNum v.1).reverse ++
            (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o)))
          (loc i sk 0 v.1 0)) := by
      rw [hb2]
      have h' := numCtr_run (M := clProgram) (L1 := QLbl.lst (.ls' s .rules) LPos.l1)
        (L2 := QLbl.lst (.ls' s .rules) LPos.l2)
        (cont := QLbl.lst (.ls' s .rules) LPos.loop) (d := Ctr.c0) rfl (by cases s <;> rfl) v.1
        v.2 (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o))
        (loc i sk 0 0 0)
      have hc : loc i sk 0 0 0 Ctr.c0 = ([] : List Unit) := rfl
      rw [hc, show List.replicate v.1 () ++ ([] : List Unit)
        = List.replicate v.1 () from List.append_nil _, loc_c0] at h'
      exact h'
    refine ⟨(fStates s).cost t.1 + (fLetters s).cost t.2.1 + (2 * v.1 + 2),
      (fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++ encNum v.1), v.2, b3, ?_, ?_, ?_, ?_, ?_⟩
    · have hc1 : (fStates s).cost t.1 ≤ 2 * ((fStates s).enc t.1).length :=
        (fStates_valid s).cost_le t.1
      have hc2 : (fLetters s).cost t.2.1 ≤ 2 * ((fLetters s).enc t.2.1).length :=
        (fLetters_valid s).cost_le t.2.1
      have hl1 : bs.length = ((fStates s).enc t.1).length + b1.length := by
        rw [hsound1, List.length_append]
      have hl2 : b1.length = ((fLetters s).enc t.2.1).length + b2.length := by
        rw [hsound2, List.length_append]
      have hl3 : b2.length = 2 * v.1 + 2 + v.2.length := by
        rw [hb2, List.length_append, Grammar.length_encNum]
      omega
    · rw [hsound1, hsound2, hb2]
      simp only [List.append_assoc]
    · have hl1 : bs.length = ((fStates s).enc t.1).length + b1.length := by
        rw [hsound1, List.length_append]
      have hl2 : b1.length = ((fLetters s).enc t.2.1).length + b2.length := by
        rw [hsound2, List.length_append]
      have hl3 : b2.length = 2 * v.1 + 2 + v.2.length := by
        rw [hb2, List.length_append, Grammar.length_encNum]
      omega
    · rw [hlen]
      exact hs3
    · rw [hlen]
      have hchain := RunsTo.trans (RunsTo.trans hr1 hr2) hpref
      have hout : (encNum v.1).reverse ++
          (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o))
          = ((fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++ encNum v.1)).reverse ++ o := by
        simp only [List.reverse_append, List.append_assoc]
      rw [hout] at hchain
      exact hchain

/-! ## The first sweep: every rule's source is a declared state

Skipping a rule is the compiled rule field; checking one reads its source as the key. -/

/-- Skipping a rule, on the first two sweeps. -/
theorem skipRule (s : Sweep) (hs : s ≠ .s3) (L : Nat)
    (hdsp0 : clProgram (QLbl.sw s .dsp)
      = loopCtr .skip (QLbl.num (.sn' s .rs) NPos.p1) (QLbl.sw s .kn1))
    (r : RuleTuple) (x x' o : List Bool)
    (sk rem i : Nat) (hxL : x.length ≤ L) (_hrem : rem ≤ L)
    (hspec : (fRule s).spec x = some (r, x')) :
    ∃ (j : Nat) (c : List Bool), j ≤ 2 * L + 1 ∧ x = c ++ x' ∧ RunsTo clProgram j
      (cfg .start (QLbl.sw s .dsp) x o (loc i (sk + 1) 0 rem 0))
      (cfg .start (QLbl.lst (.ls' s .rules) LPos.loop) x' (c.reverse ++ o)
        (loc i sk 0 rem 0)) := by
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw s .dsp) x o (loc i (sk + 1) 0 rem 0))
      (cfg .start (QLbl.num (.sn' s .rs) NPos.p1) x o (loc i sk 0 rem 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw s .dsp) (QLbl.num (.sn' s .rs) NPos.p1) (QLbl.sw s .kn1) Ctr.skip
      hdsp0
      .start x o (loc i (sk + 1) 0 rem 0) (List.replicate sk ())
      (by rw [loc_skip_val]; exact List.replicate_succ ..)
    rw [loc_skip] at h
    exact RunsTo.one h
  have hrule := (fRule_valid s hs).run r x x' o (loc i sk 0 rem 0) hspec
    (fun d hd => loc_uses_rule s i sk 0 rem 0 d hd)
  have hsound : x = (fRule s).enc r ++ x' := (fRule_valid s hs).sound r x x' hspec
  have hcost : (fRule s).cost r ≤ 2 * ((fRule s).enc r).length := (fRule_valid s hs).cost_le r
  have hlen : ((fRule s).enc r).length ≤ L := by
    rw [hsound, List.length_append] at hxL
    omega
  refine ⟨1 + (fRule s).cost r, (fRule s).enc r, by omega, hsound, ?_⟩
  exact RunsTo.trans hdsp hrule

/-- Reading a rule's source as the key, on the first sweep. -/
theorem teeSrc (L : Nat) (r : RuleTuple) (x x' o : List Bool) (sk rem i : Nat)
    (k : Nat ⊕ Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fRule .s1).spec x = some (r, x')) (hki : (srcKeys r)[sk]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ 2 * L + 2 ∧ x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.sw .s1 .dsp) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.sw .s1 .park) inp (c.reverse ++ o)
          (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  -- the key is the rule's source, and `sk` must be zero
  have hsk : sk = 0 := by
    by_contra hne
    simp only [srcKeys] at hki
    rw [List.getElem?_eq_none (by simp; omega)] at hki
    simp at hki
  subst hsk
  have hkey : k = Sum.inl r.1 := by
    simp only [srcKeys, List.getElem?_cons_zero, Option.some.injEq] at hki
    exact hki.symm
  subst hkey
  show ∃ (j : Nat) (c inp : List Bool), j ≤ 2 * L + 2 ∧ x = c ++ inp ∧
    RunsTo clProgram j (cfg .start (QLbl.sw .s1 .dsp) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s1 .park) inp (c.reverse ++ o) (loc i 0 0 0 r.1))
  -- the source's bits are a prefix
  obtain ⟨m1, hm1⟩ := Table.rule_source_bits (r := r) (x := x) (rest := x')
    (by rw [show fRRule.spec = (fRule .s1).spec from rfl]; exact hspec)
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw .s1 .dsp) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s1 .kn1) x o (loc i 0 0 rem 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s1 .dsp) (QLbl.num (.sn' .s1 .rs) NPos.p1) (QLbl.sw .s1 .kn1) Ctr.skip rfl
      .start x o (loc i 0 0 rem 0) rfl)
  have hread : RunsTo clProgram (2 * r.1 + 2)
      (cfg .start (QLbl.sw .s1 .kn1) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s1 .clr0) m1 ((encNum r.1).reverse ++ o) (loc i 0 0 rem r.1)) := by
    rw [hm1]
    have h := numCtr_run (M := clProgram) (L1 := QLbl.sw .s1 .kn1) (L2 := QLbl.sw .s1 .kn2)
      (cont := QLbl.sw .s1 .clr0) (d := Ctr.key) rfl rfl r.1 m1 o (loc i 0 0 rem 0)
    have hk0 : loc i 0 0 rem 0 Ctr.key = ([] : List Unit) := rfl
    rw [hk0, show List.replicate r.1 () ++ ([] : List Unit)
      = List.replicate r.1 () from List.append_nil _, loc_key] at h
    exact h
  have hclr : RunsTo clProgram (rem + 1)
      (cfg .start (QLbl.sw .s1 .clr0) m1 ((encNum r.1).reverse ++ o) (loc i 0 0 rem r.1))
      (cfg .start (QLbl.sw .s1 .park) m1 ((encNum r.1).reverse ++ o) (loc i 0 0 0 r.1)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s1 .clr0) (cont := QLbl.sw .s1 .park) (d := Ctr.c0) rfl rem .start m1
      ((encNum r.1).reverse ++ o) (loc i 0 0 rem r.1) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_c0] at h
    exact h
  have hrle : 2 * r.1 + 2 ≤ L := by
    rw [hm1, List.length_append, Grammar.length_encNum] at hxL
    omega
  exact ⟨1 + (2 * r.1 + 2) + (rem + 1), encNum r.1, m1, by omega, hm1,
    RunsTo.trans (RunsTo.trans hdsp hread) hclr⟩

/-! ## From a traversal to a sweep's hypotheses

The prefix, the walk over the rules and the item's own read, assembled into what `sweep_pass`
asks for. Every sweep uses this; only `keys`, the dispatcher and the item's read differ. -/

theorem clLocate (s : Sweep) {α : Type} (sub : RLst) (subs : List α)
    (spec : List Bool → Option (α × List Bool)) (keys : α → List (Nat ⊕ Nat))
    (dsp park : QLbl) (sb tb pb : Nat) (hsb : sb + 1 ≤ clStep L) (htb : tb + 1 ≤ clStep L)
    (hpb : pb ≤ clStep L) {bs : List Bool}
    (hloop : clProgram (QLbl.lst (.ls' s sub) LPos.loop) = loopCtr .c0 dsp (QLbl.sw s .exh))
    (hprefix : ∀ (i sk : Nat), ∃ (j : Nat) (c x y : List Bool),
      j ≤ pb ∧ bs = c ++ x ∧ subs.length ≤ L ∧ x.length ≤ L ∧
      decCountB spec subs.length x = some (subs, y) ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs [] (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s sub) LPos.loop) x (c.reverse ++ []) (loc i sk 0 subs.length 0)))
    (hskip : ∀ (a : α) (x x' o : List Bool) (sk rem i : Nat), x.length ≤ L → rem ≤ L →
      spec x = some (a, x') →
      ∃ (j : Nat) (c : List Bool), j ≤ sb ∧ x = c ++ x' ∧ RunsTo clProgram j
        (cfg .start dsp x o (loc i (sk + (keys a).length) 0 rem 0))
        (cfg .start (QLbl.lst (.ls' s sub) LPos.loop) x' (c.reverse ++ o) (loc i sk 0 rem 0)))
    (htee : ∀ (a : α) (x x' o : List Bool) (sk rem i : Nat) (k : Nat ⊕ Nat), x.length ≤ L →
      rem ≤ L → spec x = some (a, x') → (keys a)[sk]? = some k →
      ∃ (j : Nat) (c inp : List Bool), j ≤ tb ∧ x = c ++ inp ∧ RunsTo clProgram j
        (cfg .start dsp x o (loc i sk 0 rem 0))
        (cfg .start park inp (c.reverse ++ o) (locT i 0 0 0 (idxOf k) (tagOf k))))
    (i : Nat) (k : Nat ⊕ Nat) (hki : (subs.flatMap keys)[i]? = some k) :
    ∃ (j : Nat) (inp o : List Bool), j ≤ clLoc L ∧ o.reverse ++ inp = bs ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs [] (loc i i 0 0 0))
        (cfg .start park inp o (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  obtain ⟨j1, cA, x, y, hj1, hbsA, hsl, hxL, hdc, hrun1⟩ := hprefix i i
  obtain ⟨j2, c2, inp, hj2, hsplit2, hrun2⟩ :=
    Table.locate_gen (QLbl.lst (.ls' s sub) LPos.loop) dsp park (QLbl.sw s .exh) keys
      spec L sb tb hloop hskip htee subs x y (cA.reverse ++ []) i i k hxL hsl hdc hki
  have hout : c2.reverse ++ (cA.reverse ++ ([] : List Bool)) = (cA ++ c2).reverse := by
    simp only [List.reverse_append, List.append_nil]
  rw [hout] at hrun2
  refine ⟨j1 + j2, inp, (cA ++ c2).reverse, ?_, ?_, RunsTo.trans hrun1 hrun2⟩
  · have hmul : subs.length * (sb + 1) ≤ L * clStep L := Nat.mul_le_mul (by omega) (by omega)
    have hmul2 : (L + 2) * clStep L = L * clStep L + clStep L + clStep L := by
      rw [show L + 2 = L + 1 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [clLoc]
    omega
  · rw [List.reverse_reverse, hbsA, hsplit2, List.append_assoc]

theorem clExhaust (s : Sweep) {α : Type} (sub : RLst) (subs : List α)
    (spec : List Bool → Option (α × List Bool)) (keys : α → List (Nat ⊕ Nat))
    (dsp : QLbl) (sb pb : Nat) (hsb : sb + 1 ≤ clStep L) (hpb : pb ≤ clStep L) {bs : List Bool}
    (hloop : clProgram (QLbl.lst (.ls' s sub) LPos.loop) = loopCtr .c0 dsp (QLbl.sw s .exh))
    (hprefix : ∀ (i sk : Nat), ∃ (j : Nat) (c x y : List Bool),
      j ≤ pb ∧ bs = c ++ x ∧ subs.length ≤ L ∧ x.length ≤ L ∧
      decCountB spec subs.length x = some (subs, y) ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs [] (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s sub) LPos.loop) x (c.reverse ++ []) (loc i sk 0 subs.length 0)))
    (hskip : ∀ (a : α) (x x' o : List Bool) (sk rem i : Nat), x.length ≤ L → rem ≤ L →
      spec x = some (a, x') →
      ∃ (j : Nat) (c : List Bool), j ≤ sb ∧ x = c ++ x' ∧ RunsTo clProgram j
        (cfg .start dsp x o (loc i (sk + (keys a).length) 0 rem 0))
        (cfg .start (QLbl.lst (.ls' s sub) LPos.loop) x' (c.reverse ++ o) (loc i sk 0 rem 0))) :
    ∃ (j : Nat) (inp o : List Bool), j ≤ clLoc L ∧ o.reverse ++ inp = bs ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs []
          (loc (subs.flatMap keys).length (subs.flatMap keys).length 0 0 0))
        (cfg .start (QLbl.sw s .exh) inp o (loc (subs.flatMap keys).length 0 0 0 0)) := by
  obtain ⟨j1, cA, x, y, hj1, hbsA, hsl, hxL, hdc, hrun1⟩ :=
    hprefix (subs.flatMap keys).length (subs.flatMap keys).length
  obtain ⟨j2, c2, hj2, hsplit2, hrun2⟩ :=
    Table.exhaust_gen (QLbl.lst (.ls' s sub) LPos.loop) dsp (QLbl.sw s .exh) keys
      spec L sb hloop hskip subs x y (cA.reverse ++ [])
      (subs.flatMap keys).length (subs.flatMap keys).length hxL hsl hdc (Nat.le_refl _)
  rw [Nat.sub_self] at hrun2
  have hout : c2.reverse ++ (cA.reverse ++ ([] : List Bool)) = (cA ++ c2).reverse := by
    simp only [List.reverse_append, List.append_nil]
  rw [hout] at hrun2
  refine ⟨j1 + j2, y, (cA ++ c2).reverse, ?_, ?_, RunsTo.trans hrun1 hrun2⟩
  · have hmul : subs.length * (sb + 1) ≤ L * clStep L := Nat.mul_le_mul (by omega) (by omega)
    have hmul2 : (L + 2) * clStep L = L * clStep L + clStep L + clStep L := by
      rw [show L + 2 = L + 1 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [clLoc]
    omega
  · rw [List.reverse_reverse, hbsA, hsplit2, List.append_assoc]

/-- The rules list, as the subject of a sweep's traversal. -/
theorem clPrefixRules (s : Sweep) {bs : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, [])) (hL : bs.length = L) (i sk : Nat) :
    ∃ (j : Nat) (c x y : List Bool),
      j ≤ 4 * L + 2 ∧ bs = c ++ x ∧ t.2.2.1.length ≤ L ∧ x.length ≤ L ∧
      decCountB (fRule s).spec t.2.2.1.length x = some (t.2.2.1, y) ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs [] (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .rules) LPos.loop) x (c.reverse ++ [])
          (loc i sk 0 t.2.2.1.length 0)) := by
  obtain ⟨j1, cA, x, y, hj1, hbsA, hrl, hdc, hrun1⟩ := clPassA s h i sk []
  refine ⟨j1, cA, x, y, by omega, hbsA, by omega, ?_, hdc, hrun1⟩
  rw [← hL, hbsA, List.length_append]
  omega

/-! ## The sizes the bounds need

Every key a sweep checks is a unary number inside the encoding, so it is bounded by the input
length — which is what makes the scan's bound uniform. -/

theorem flat_len_le {α : Type} (enc : α → List Bool) :
    ∀ (as : List α) (a : α), a ∈ as → (enc a).length ≤ (as.flatMap enc).length := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    intro a ha
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 ha with hx | hx
    · rw [hx]
      omega
    · have := ih a hx
      omega

theorem rules_bits {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∀ r ∈ t.2.2.1, (fQRule.enc r).length ≤ bs.length := by
  intro r hr
  obtain ⟨j1, cA, x, y, hj1, hbsA, hrl, hdc, hrun1⟩ := clPassA .s1 h 0 0 []
  have hsound : x = t.2.2.1.flatMap (fRule .s1).enc ++ y :=
    Silmaril.Proofs.Computability.Pds.Grammar.decCountB_sound (fRule .s1).spec (fRule .s1).enc
      (fun a bs' rest' hh => (fRule_valid .s1 (by decide)).sound a bs' rest' hh)
      t.2.2.1.length x t.2.2.1 y hdc
  have h1 := flat_len_le (fRule .s1).enc t.2.2.1 r hr
  have h2 : bs.length = cA.length + x.length := by rw [hbsA, List.length_append]
  have h3 : x.length = (t.2.2.1.flatMap (fRule .s1).enc).length + y.length := by
    rw [hsound, List.length_append]
  have h4 : (fQRule.enc r).length = ((fRule .s1).enc r).length := rfl
  omega

theorem src_bits (r : RuleTuple) : 2 * r.1 + 2 ≤ (fQRule.enc r).length := by
  have h : (fQRule.enc r).length
      = (encNum r.1).length + ((encNum r.2.1).length + (encListB encTargetB r.2.2).length) := by
    show (encNum r.1 ++ (encNum r.2.1 ++ encListB encTargetB r.2.2)).length = _
    simp only [List.length_append]
  rw [h, Grammar.length_encNum]
  omega

theorem pop_bits (r : RuleTuple) : 2 * r.2.1 + 2 ≤ (fQRule.enc r).length := by
  have h : (fQRule.enc r).length
      = (encNum r.1).length + ((encNum r.2.1).length + (encListB encTargetB r.2.2).length) := by
    show (encNum r.1 ++ (encNum r.2.1 ++ encListB encTargetB r.2.2)).length = _
    simp only [List.length_append]
  rw [h, Grammar.length_encNum, Grammar.length_encNum]
  omega

theorem tgt_bits (r : RuleTuple) (tg : TargetTuple) (htg : tg ∈ r.2.2) :
    2 * tg.1 + 2 ≤ (fQRule.enc r).length := by
  have h : (fQRule.enc r).length
      = (encNum r.1).length + ((encNum r.2.1).length + (encListB encTargetB r.2.2).length) := by
    show (encNum r.1 ++ (encNum r.2.1 ++ encListB encTargetB r.2.2)).length = _
    simp only [List.length_append]
  have h2 : (encListB encTargetB r.2.2).length
      = (encNum r.2.2.length).length + (r.2.2.flatMap encTargetB).length := by
    show (encNum r.2.2.length ++ r.2.2.flatMap encTargetB).length = _
    simp only [List.length_append]
  have h3 := flat_len_le encTargetB r.2.2 tg htg
  have h4 : (encTargetB tg).length = (encNum tg.1).length + (encListB encNum tg.2).length := by
    show (encNum tg.1 ++ encListB encNum tg.2).length = _
    simp only [List.length_append]
  rw [h, h2]
  rw [Grammar.length_encNum] at h4
  omega

/-! ## The tables -/

/-- The declared-states table, as a sweep's scan sees it. -/
theorem statesTable {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∃ r1 : List Bool, bs = encNum t.1.length ++ (t.1.flatMap encStateB ++ r1) := by
  obtain ⟨r1, hdec⟩ := Silmaril.Proofs.Computability.Pds.Integrate.states_decomp h
  exact ⟨r1, by
    rw [hdec]
    show _ = encNum ((toQuery t).states).length ++ (((toQuery t).states).flatMap encStateB ++ r1)
    rfl⟩

/-- Every declared state's index, and their number, is bounded by the input length. -/
theorem states_idx_le {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    (∀ i ∈ t.1.map idxOf, i ≤ bs.length) ∧ t.1.length ≤ bs.length := by
  obtain ⟨r1, hdec⟩ := statesTable h
  have hflat : t.1.flatMap encStateB = elemsBitsOf t.1 := rfl
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨x, hx, hix⟩ := List.mem_map.1 hi
    have h1 := Silmaril.Proofs.Computability.Pds.Work.idx_le_elemsBits t.1 x hx
    rw [hdec]
    simp only [List.length_append]
    rw [hflat] at *
    omega
  · have h1 := Silmaril.Proofs.Computability.Pds.Work.length_le_elemsBits t.1
    rw [hdec]
    simp only [List.length_append]
    rw [hflat] at *
    omega

/-! ## The verdicts, as `sweep_pass` wants them -/

/-- Two bits of the encoding are always there, which is all the clearing costs need. -/
theorem bs_pos {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    2 ≤ bs.length := by
  obtain ⟨r1, hdec⟩ := statesTable h
  rw [hdec, List.length_append, Grammar.length_encNum]
  omega

/-- The membership verdict, on a key the table contains. -/
theorem goodPlain (site : SwSite QLbl) (bs : List Bool)
    (hrvd : clProgram site.rvd = flagContStmt site.clrF)
    (hclrF : clProgram site.clrF = clearStmt .flag site.clrF site.clrK)
    (i : Nat) (k : Nat ⊕ Nat) (m : Nat) (hm : 0 < m) (hmle : m ≤ bs.length)
    (htag : tagOf k ≤ bs.length) :
    ∃ (j tt : Nat), j ≤ bs.length + 2 ∧ tt ≤ bs.length ∧ RunsTo clProgram j
      (cfg .start site.rvd [] bs.reverse (vflT i m (idxOf k) (tagOf k)))
      (cfg .start site.clrK [] bs.reverse (vflT i 0 (idxOf k) tt)) := by
  obtain ⟨hg, -⟩ := Table.verdict_plain site bs hrvd hclrF i m (idxOf k) (tagOf k)
  obtain ⟨j, hj, hrun⟩ := hg hm
  exact ⟨j, tagOf k, by omega, htag, hrun⟩

/-- And on one it does not. -/
theorem badPlain (site : SwSite QLbl) (bs : List Bool)
    (hrvd : clProgram site.rvd = flagContStmt site.clrF)
    (hclrF : clProgram site.clrF = clearStmt .flag site.clrF site.clrK)
    (i : Nat) (k : Nat ⊕ Nat) (m : Nat) (hm : m = 0) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ bs.length + 2 ∧ RunsTo clProgram j
      (cfg .start site.rvd [] bs.reverse (vflT i m (idxOf k) (tagOf k))) c ∧ Halted clProgram c ∧
      accepts c = false := by
  obtain ⟨-, hbd⟩ := Table.verdict_plain site bs hrvd hclrF i m (idxOf k) (tagOf k)
  obtain ⟨j, c, hj, hrun, hhalt, hacc⟩ := hbd hm
  exact ⟨j, c, by omega, hrun, hhalt, hacc⟩

/-! ## The first sweep, as a pass -/

/-- The declared-states table's hits are the **tagged** key's membership. -/
theorem hits_states (t : QueryTuple) (k : Nat ⊕ Nat) :
    0 < countHits (idxOf k) (tagOf k) idxOf tagOf t.1 ↔ (decide (k ∈ t.1)) = true := by
  rw [Silmaril.Proofs.Computability.Pds.Work.countHits_state k t.1,
    Silmaril.Proofs.Computability.Pds.Work.countMatches_pos_iff]
  simp

/-- The alphabet table's hits are an untagged key's membership. -/
theorem hits_letters (t : QueryTuple) (k : Nat ⊕ Nat) (hk : tagOf k = 0) :
    0 < countHits (idxOf k) (tagOf k) id (fun _ => 0) t.2.1
      ↔ (decide (idxOf k ∈ t.2.1)) = true := by
  rw [hk, Silmaril.Proofs.Computability.Pds.Work.countHits_num_pos]
  simp

/-- Sweep one's and two's keys are control roots, so their tag is zero. -/
theorem srcKeys_tag (r : RuleTuple) (k : Nat ⊕ Nat) (hk : k ∈ srcKeys r) : tagOf k = 0 := by
  simp only [srcKeys, List.mem_singleton] at hk
  rw [hk]
  rfl

theorem popKeys_tag (r : RuleTuple) (k : Nat ⊕ Nat) (hk : k ∈ popKeys r) : tagOf k = 0 := by
  simp only [popKeys, List.mem_singleton] at hk
  rw [hk]
  rfl

theorem locKeys_tag (r : RuleTuple) (k : Nat ⊕ Nat) (hk : k ∈ locKeys r) : tagOf k = 0 := by
  obtain ⟨tg, -, hv⟩ := List.mem_map.1 (by rw [locKeys] at hk; exact hk)
  rw [← hv]
  rfl

theorem eletKeys_tag (e : EdgeTuple) (k : Nat ⊕ Nat) (hk : k ∈ eletKeys e) : tagOf k = 0 := by
  simp only [eletKeys, List.mem_singleton] at hk
  rw [hk]
  rfl

/-- The first sweep's key list has one entry per rule. -/
theorem srcKeys_len (rs : List RuleTuple) : (rs.flatMap srcKeys).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, ih, srcKeys, List.length_cons, List.length_nil,
      List.length_cons]
    omega

theorem popKeys_len (rs : List RuleTuple) : (rs.flatMap popKeys).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, ih, popKeys, List.length_cons, List.length_nil,
      List.length_cons]
    omega

/-- **The first sweep is a pass**: it decides that every rule's source is a declared state. -/
theorem pass1 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s1 .states) LPos.l1)
      (QLbl.lst (.ls' .s2 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.1.flatMap srcKeys).all fun k => decide (k ∈ t.1)) := by
  obtain ⟨r1, hdec⟩ := statesTable h
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hbs2 := bs_pos h
  have hks : (t.2.2.1.flatMap srcKeys).length ≤ bs.length := by
    rw [srcKeys_len]
    obtain ⟨j1, cA, x, y, hj1, hbsA, hrl, hdc, hrun1⟩ := clPassA .s1 h 0 0 []
    omega
  have hkle : ∀ k ∈ t.2.2.1.flatMap srcKeys, idxOf k ≤ bs.length := by
    intro k hk
    obtain ⟨r, hr, hmem⟩ := List.mem_flatMap.1 hk
    have h1 := rules_bits h r hr
    have h2 := src_bits r
    have h3 : k = Sum.inl r.1 := by
      simp only [srcKeys, List.mem_singleton] at hmem
      exact hmem
    rw [h3]
    show r.1 ≤ bs.length
    omega
  have hp := Table.sweep_pass sw1 sw1_ok (tblStates_ok .s1 (by decide)) bs []
    bs r1 t.1 0 (by rw [List.nil_append]) hdec
    (fun i ki ti => by
      rw [List.reverse_nil]
      exact RunsTo.refl clProgram _)
    hasle hitems (clLoc bs.length) (bs.length + 2) le_rfl (t.2.2.1.flatMap srcKeys)
    (fun k => decide (k ∈ t.1)) hks hkle
    (fun i k hmem hok => by
      obtain ⟨r, hr, hm⟩ := List.mem_flatMap.1 hmem
      refine goodPlain sw1 bs rfl rfl i k _ ((hits_states t k).2 hok) ?_ ?_
      · have := Silmaril.Proofs.Computability.Pds.Work.countHits_le (idxOf k) (tagOf k) idxOf
          tagOf t.1
        omega
      · rw [srcKeys_tag r k hm]
        omega)
    (fun i k hmem hok => by
      refine badPlain sw1 bs rfl rfl i k _ ?_
      by_contra hne
      have := (hits_states t k).1 (by omega)
      rw [hok] at this
      simp at this)
    (fun i k hki =>
      clLocate .s1 .rules t.2.2.1 (fRule .s1).spec srcKeys (QLbl.sw .s1 .dsp)
        (QLbl.sw .s1 .park) (2 * bs.length + 1) (2 * bs.length + 2) (4 * bs.length + 2)
        (by rw [clStep]; omega) (by rw [clStep]; omega) (by rw [clStep]; omega) rfl
        (clPrefixRules .s1 h rfl)
        (fun r x x' o sk rem i hxL hrem hspec => by
          have h' := skipRule .s1 (by decide) bs.length rfl r x x' o sk rem i hxL hrem hspec
          rw [show (srcKeys r).length = 1 from rfl]
          exact h')
        (fun r x x' o sk rem i k hxL hrem hspec hki' =>
          teeSrc bs.length r x x' o sk rem i k hxL hrem hspec hki')
        i k hki)
    (clExhaust .s1 .rules t.2.2.1 (fRule .s1).spec srcKeys (QLbl.sw .s1 .dsp)
      (2 * bs.length + 1) (4 * bs.length + 2) (by rw [clStep]; omega) (by rw [clStep]; omega)
      rfl (clPrefixRules .s1 h rfl)
      (fun r x x' o sk rem i hxL hrem hspec => by
        have h' := skipRule .s1 (by decide) bs.length rfl r x x' o sk rem i hxL hrem hspec
        rw [show (srcKeys r).length = 1 from rfl]
        exact h'))
  have hp2 : Pass clProgram bs (QLbl.lst (.ls' .s1 .states) LPos.l1)
      (QLbl.lst (.ls' .s2 .states) LPos.l1)
      (((t.2.2.1.flatMap srcKeys).length + 1) *
        (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4)))
      ((t.2.2.1.flatMap srcKeys).all fun k => decide (k ∈ t.1)) := hp
  refine Table.Pass.mono hp2 ?_
  have hmul : ((t.2.2.1.flatMap srcKeys).length + 1) *
      (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4))
      ≤ (bs.length + 1) * (clRound bs.length + (3 * bs.length + 4)) := by
    refine Nat.mul_le_mul (by omega) ?_
    rw [clRound, swRound, swRound]
    omega
  rw [clSweep]
  omega

/-! ## The second sweep: every rule's popped symbol is a declared letter

The traversal is the first sweep's; the item's read passes over the source and tallies the
popped symbol, and the **table is the alphabet** — the operation's prelude reads the states
field to reach it. -/

/-- A rule's first two fields, as specifications and as bits. -/
theorem rule_parts {r : RuleTuple} {x x' : List Bool} (h : fQRule.spec x = some (r, x')) :
    ∃ m1 m2, specNum x = some (r.1, m1) ∧ specNum m1 = some (r.2.1, m2) ∧
      x = encNum r.1 ++ m1 ∧ m1 = encNum r.2.1 ++ m2 := by
  rw [show fQRule.spec = prodSpec specNum (prodSpec specNum fQTargets.spec) from rfl] at h
  simp only [prodSpec] at h
  cases h1 : specNum x with
  | none => simp [h1] at h
  | some v1 =>
    simp only [h1] at h
    cases h2 : specNum v1.2 with
    | none => simp [h2] at h
    | some v2 =>
      simp only [h2] at h
      cases h3 : fQTargets.spec v2.2 with
      | none => simp [h3] at h
      | some v3 =>
        simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
        have hr1 : r.1 = v1.1 := by rw [← h.1]
        have hr2 : r.2.1 = v2.1 := by rw [← h.1]
        refine ⟨v1.2, v2.2, by rw [hr1], by rw [hr2]; exact h2, ?_, ?_⟩
        · rw [hr1]
          exact Grammar.specNum_sound x v1.1 v1.2 h1
        · rw [hr2]
          exact Grammar.specNum_sound v1.2 v2.1 v2.2 h2

/-- Reading a rule's popped symbol as the key, on the second sweep. -/
theorem teePop (L : Nat) (r : RuleTuple) (x x' o : List Bool) (sk rem i : Nat)
    (k : Nat ⊕ Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fRule .s2).spec x = some (r, x')) (hki : (popKeys r)[sk]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ 3 * L + 2 ∧ x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.sw .s2 .dsp) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.sw .s2 .park) inp (c.reverse ++ o)
          (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  have hsk : sk = 0 := by
    by_contra hne
    simp only [popKeys] at hki
    rw [List.getElem?_eq_none (by simp; omega)] at hki
    simp at hki
  subst hsk
  have hkey : k = Sum.inl r.2.1 := by
    simp only [popKeys, List.getElem?_cons_zero, Option.some.injEq] at hki
    exact hki.symm
  subst hkey
  show ∃ (j : Nat) (c inp : List Bool), j ≤ 3 * L + 2 ∧ x = c ++ inp ∧
    RunsTo clProgram j (cfg .start (QLbl.sw .s2 .dsp) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s2 .park) inp (c.reverse ++ o) (loc i 0 0 0 r.2.1))
  obtain ⟨m1, m2, hs1, hs2, hb1, hb2⟩ := rule_parts (r := r) (x := x) (x' := x')
    (by rw [show fQRule.spec = (fRule .s2).spec from rfl]; exact hspec)
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw .s2 .dsp) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s2 .kn1) x o (loc i 0 0 rem 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s2 .dsp) (QLbl.num (.sn' .s2 .rs) NPos.p1) (QLbl.sw .s2 .kn1) Ctr.skip rfl
      .start x o (loc i 0 0 rem 0) rfl)
  -- the source, read plainly
  have hsrcField : Valid clProgram (unaryF (QLbl.sw .s2 .kn1) (QLbl.sw .s2 .pn1)) :=
    Grammar.unaryF_valid (QLbl.sw .s2 .kn1) (QLbl.sw .s2 .kn2) (QLbl.sw .s2 .pn1) rfl rfl
  have hsrc : RunsTo clProgram (2 * r.1 + 2)
      (cfg .start (QLbl.sw .s2 .kn1) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s2 .pn1) m1 ((encNum r.1).reverse ++ o) (loc i 0 0 rem 0)) := by
    exact hsrcField.run r.1 x m1 o (loc i 0 0 rem 0) hs1 (fun d hd => by
      simp [unaryF, usesNone] at hd)
  -- the popped symbol, tallied
  have hpop : RunsTo clProgram (2 * r.2.1 + 2)
      (cfg .start (QLbl.sw .s2 .pn1) m1 ((encNum r.1).reverse ++ o) (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s2 .clr0) m2
        ((encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o)) (loc i 0 0 rem r.2.1)) := by
    rw [hb2]
    have h := numCtr_run (M := clProgram) (L1 := QLbl.sw .s2 .pn1) (L2 := QLbl.sw .s2 .pn2)
      (cont := QLbl.sw .s2 .clr0) (d := Ctr.key) rfl rfl r.2.1 m2
      ((encNum r.1).reverse ++ o) (loc i 0 0 rem 0)
    have hk0 : loc i 0 0 rem 0 Ctr.key = ([] : List Unit) := rfl
    rw [hk0, show List.replicate r.2.1 () ++ ([] : List Unit)
      = List.replicate r.2.1 () from List.append_nil _, loc_key] at h
    exact h
  have hclr : RunsTo clProgram (rem + 1)
      (cfg .start (QLbl.sw .s2 .clr0) m2
        ((encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o)) (loc i 0 0 rem r.2.1))
      (cfg .start (QLbl.sw .s2 .park) m2
        ((encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o)) (loc i 0 0 0 r.2.1)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s2 .clr0) (cont := QLbl.sw .s2 .park) (d := Ctr.c0) rfl rem .start m2
      ((encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o)) (loc i 0 0 rem r.2.1) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_c0] at h
    exact h
  have hle1 : 2 * r.1 + 2 ≤ L := by
    rw [hb1, List.length_append, Grammar.length_encNum] at hxL
    omega
  have hle2 : 2 * r.2.1 + 2 ≤ L := by
    rw [hb1, hb2, List.length_append, List.length_append, Grammar.length_encNum,
      Grammar.length_encNum] at hxL
    omega
  refine ⟨1 + (2 * r.1 + 2) + (2 * r.2.1 + 2) + (rem + 1), encNum r.1 ++ encNum r.2.1, m2,
    by omega, by rw [hb1, hb2, List.append_assoc], ?_⟩
  have hout : (encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o)
      = (encNum r.1 ++ encNum r.2.1).reverse ++ o := by
    simp only [List.reverse_append, List.append_assoc]
  rw [← hout]
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans hdsp hsrc) hpop) hclr

/-- Every item contributes at least one bit, so a list is no longer than its encoding. -/
theorem len_le_flat {α : Type} (enc : α → List Bool) (hne : ∀ a, 1 ≤ (enc a).length) :
    ∀ (as : List α), as.length ≤ (as.flatMap enc).length := by
  intro as
  induction as with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := hne x
    omega

/-- The alphabet table, as the second sweep's scan sees it: the states field is its prelude. -/
theorem lettersTable {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∃ (mid r2 : List Bool), bs = (fPStates .s2).enc t.1 ++ mid ∧
      mid = encNum t.2.1.length ++ (t.2.1.flatMap encNum ++ r2) ∧
      (fPStates .s2).spec bs = some (t.1, mid) := by
  obtain ⟨b1, b2, b3, hs1, hs2, hs3⟩ := Table.query_fields h
  have hsound1 : bs = fQStates.enc t.1 ++ b1 := fQStates_valid.sound t.1 bs b1 hs1
  have hsound2 : b1 = fQLetters.enc t.2.1 ++ b2 := fQLetters_valid.sound t.2.1 b1 b2 hs2
  refine ⟨b1, b2, hsound1, ?_, hs1⟩
  rw [hsound2, show fQLetters.enc t.2.1 = encListB encNum t.2.1 from rfl, encListB,
    List.append_assoc]

/-- The alphabet table, as the fifth sweep's scan sees it. -/
theorem lettersTable5 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∃ (mid r2 : List Bool), bs = (fPStates .s5).enc t.1 ++ mid ∧
      mid = encNum t.2.1.length ++ (t.2.1.flatMap encNum ++ r2) ∧
      (fPStates .s5).spec bs = some (t.1, mid) := by
  obtain ⟨mid, r2, hb, hm, hspec⟩ := lettersTable h
  exact ⟨mid, r2, hb, hm, hspec⟩

/-- Every declared letter, and their number, is bounded by the input length. -/
theorem letters_le {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    (∀ n ∈ t.2.1.map id, n ≤ bs.length) ∧ t.2.1.length ≤ bs.length := by
  obtain ⟨mid, r2, hb, hm, hspec⟩ := lettersTable h
  have hlen : bs.length = ((fPStates .s2).enc t.1).length
      + ((encNum t.2.1.length).length + ((t.2.1.flatMap encNum).length + r2.length)) := by
    rw [hb, hm]
    simp only [List.length_append]
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, hm', hnm⟩ := List.mem_map.1 hn
    have h1 := flat_len_le encNum t.2.1 m hm'
    rw [Grammar.length_encNum] at h1
    simp only [id] at hnm
    omega
  · have h1 := len_le_flat encNum (fun k => by rw [Grammar.length_encNum]; omega) t.2.1
    omega

/-- **The second sweep is a pass**: it decides that every rule's popped symbol is a declared
letter — the same traversal, a different key, and the **alphabet** as the table. -/
theorem pass2 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s2 .states) LPos.l1)
      (QLbl.lst (.ls' .s3 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.1.flatMap popKeys).all fun k => decide (idxOf k ∈ t.2.1)) := by
  obtain ⟨mid, r2, hb, hm, hspec⟩ := lettersTable h
  obtain ⟨hitems, hasle⟩ := letters_le h
  have hbs2 := bs_pos h
  have hks : (t.2.2.1.flatMap popKeys).length ≤ bs.length := by
    rw [popKeys_len]
    obtain ⟨j1, cA, x, y, hj1, hbsA, hrl, hdc, hrun1⟩ := clPassA .s2 h 0 0 []
    omega
  have hkle : ∀ k ∈ t.2.2.1.flatMap popKeys, idxOf k ≤ bs.length := by
    intro k hk
    obtain ⟨r, hr, hmem⟩ := List.mem_flatMap.1 hk
    have h1 := rules_bits h r hr
    have h2 := pop_bits r
    have h3 : k = Sum.inl r.2.1 := by
      simp only [popKeys, List.mem_singleton] at hmem
      exact hmem
    rw [h3]
    show r.2.1 ≤ bs.length
    omega
  have hcost : (fPStates .s2).cost t.1 ≤ 2 * bs.length + 2 := by
    have h1 := (fPStates_valid .s2).cost_le t.1
    have h2 : bs.length = ((fPStates .s2).enc t.1).length + mid.length := by
      rw [hb, List.length_append]
    omega
  have hp := Table.sweep_pass sw2 sw2_ok tblLetters_ok bs ((fPStates .s2).enc t.1) mid r2
    t.2.1 ((fPStates .s2).cost t.1) hb hm
    (fun i ki ti => by
      have h' := (fPStates_valid .s2).run t.1 bs mid [] (locT i 0 0 0 ki ti) hspec
        (fun d hd => locT_uses_pstates .s2 i 0 0 ki ti d hd)
      rw [List.append_nil] at h'
      exact h')
    hasle hitems (clLoc bs.length) (bs.length + 2) le_rfl (t.2.2.1.flatMap popKeys)
    (fun k => decide (idxOf k ∈ t.2.1)) hks hkle
    (fun i k hmem hok => by
      obtain ⟨r, hr, hmm⟩ := List.mem_flatMap.1 hmem
      refine goodPlain sw2 bs rfl rfl i k _
        ((hits_letters t k (popKeys_tag r k hmm)).2 hok) ?_ ?_
      · have := Silmaril.Proofs.Computability.Pds.Work.countHits_le (idxOf k) (tagOf k) id
          (fun _ => 0) t.2.1
        omega
      · rw [popKeys_tag r k hmm]
        omega)
    (fun i k hmem hok => by
      obtain ⟨r, hr, hmm⟩ := List.mem_flatMap.1 hmem
      refine badPlain sw2 bs rfl rfl i k _ ?_
      by_contra hne
      have := (hits_letters t k (popKeys_tag r k hmm)).1 (by omega)
      rw [hok] at this
      simp at this)
    (fun i k hki =>
      clLocate .s2 .rules t.2.2.1 (fRule .s2).spec popKeys (QLbl.sw .s2 .dsp)
        (QLbl.sw .s2 .park) (2 * bs.length + 1) (3 * bs.length + 2) (4 * bs.length + 2)
        (by rw [clStep]; omega) (by rw [clStep]; omega) (by rw [clStep]; omega) rfl
        (clPrefixRules .s2 h rfl)
        (fun r x x' o sk rem i hxL hrem hspec' => by
          have h' := skipRule .s2 (by decide) bs.length rfl r x x' o sk rem i hxL hrem hspec'
          rw [show (popKeys r).length = 1 from rfl]
          exact h')
        (fun r x x' o sk rem i k hxL hrem hspec' hki' =>
          teePop bs.length r x x' o sk rem i k hxL hrem hspec' hki')
        i k hki)
    (clExhaust .s2 .rules t.2.2.1 (fRule .s2).spec popKeys (QLbl.sw .s2 .dsp)
      (2 * bs.length + 1) (4 * bs.length + 2) (by rw [clStep]; omega) (by rw [clStep]; omega)
      rfl (clPrefixRules .s2 h rfl)
      (fun r x x' o sk rem i hxL hrem hspec' => by
        have h' := skipRule .s2 (by decide) bs.length rfl r x x' o sk rem i hxL hrem hspec'
        rw [show (popKeys r).length = 1 from rfl]
        exact h'))
  have hp2 : Pass clProgram bs (QLbl.lst (.ls' .s2 .states) LPos.l1)
      (QLbl.lst (.ls' .s3 .states) LPos.l1)
      (((t.2.2.1.flatMap popKeys).length + 1) *
        (swRound bs.length (clLoc bs.length) ((fPStates .s2).cost t.1) + (3 * bs.length + 4)))
      ((t.2.2.1.flatMap popKeys).all fun k => decide (idxOf k ∈ t.2.1)) := hp
  refine Table.Pass.mono hp2 ?_
  have hmul : ((t.2.2.1.flatMap popKeys).length + 1) *
      (swRound bs.length (clLoc bs.length) ((fPStates .s2).cost t.1) + (3 * bs.length + 4))
      ≤ (bs.length + 1) * (clRound bs.length + (3 * bs.length + 4)) := by
    refine Nat.mul_le_mul (by omega) ?_
    rw [clRound, swRound, swRound]
    omega
  rw [clSweep]
  omega

/-! ## The third sweep: every target's control location is a declared state

The dispatch is **inside** a rule, at each target, with the same global skip countdown — so the
keys of one item are its targets' locations, and no nested index is needed. -/

theorem locI_uses_target (s : Sweep) (i sk bk n1 rem key : Nat) (d : Ctr)
    (hd : (fTarget s).uses d = true) : locI i sk bk n1 rem key d = [] := by
  revert hd
  cases d <;>
    simp [locI, locTI, wst, rstsI, Clause.fTarget, fListAt, fNumAt, prodF, listF, unaryF, usesOr,
      usesAdd, usesNone, lstCtr]

/-- A rule's three fields, as specifications and as bits. -/
theorem rule_targets {r : RuleTuple} {x x' : List Bool} (h : fQRule.spec x = some (r, x')) :
    ∃ m1 m2 m3, specNum x = some (r.1, m1) ∧ x = encNum r.1 ++ m1 ∧
      specNum m1 = some (r.2.1, m2) ∧ m1 = encNum r.2.1 ++ m2 ∧
      m2 = encNum r.2.2.length ++ m3 ∧
      decCountB fQTarget.spec r.2.2.length m3 = some (r.2.2, x') := by
  obtain ⟨m1, m2, hs1, hs2, hb1, hb2⟩ := rule_parts h
  rw [show fQRule.spec = prodSpec specNum (prodSpec specNum fQTargets.spec) from rfl] at h
  simp only [prodSpec, hs1, hs2] at h
  cases h3 : fQTargets.spec m2 with
  | none => simp [h3] at h
  | some v3 =>
    simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
    have ht : r.2.2 = v3.1 := by rw [← h.1]
    have hx' : v3.2 = x' := h.2
    rw [show fQTargets.spec = decListB fQTarget.spec from rfl, decListB] at h3
    cases hn : Stage.decNatBits m2 with
    | none => simp [hn] at h3
    | some w =>
      simp only [hn] at h3
      have hlen : v3.1.length = w.1 :=
        Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length fQTarget.spec w.1 w.2 _ _ h3
      refine ⟨m1, m2, w.2, hs1, hb1, hs2, hb2, ?_, ?_⟩
      · rw [ht, hlen]
        exact Grammar.specNum_sound m2 w.1 w.2 hn
      · rw [ht, hlen, ← hx']
        exact h3

/-- **Skipping all of a rule's targets**: the inner loop pops one skip tick per target and
reads each with the compiled target field. -/
theorem s3_skipTargets (L i rem : Nat) :
    ∀ (ts : List TargetTuple) (x y o : List Bool) (sk : Nat), x.length ≤ L → rem ≤ L →
      decCountB (fTarget .s3).spec ts.length x = some (ts, y) →
      ∃ (j : Nat) (c : List Bool), j ≤ ts.length * (2 * L + 3) + 1 ∧ x = c ++ y ∧
        RunsTo clProgram j
          (cfg .start (QLbl.lst (.ls' .s3 .targets) LPos.loop) x o
            (locI i (sk + ts.length) 0 ts.length rem 0))
          (cfg .start (QLbl.lst (.ls' .s3 .rules) LPos.loop) y (c.reverse ++ o)
            (locI i sk 0 0 rem 0)) := by
  intro ts
  induction ts with
  | nil =>
    intro x y o sk _ _ hc
    simp only [List.length_nil] at hc
    rw [decCountB] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    refine ⟨1, [], by simp, by simp, ?_⟩
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.lst (.ls' .s3 .targets) LPos.loop) (QLbl.sw .s3 .tdsp)
      (QLbl.lst (.ls' .s3 .rules) LPos.loop) Ctr.c1 rfl .start x o
      (locI i (sk + 0) 0 0 rem 0) rfl
    simpa using RunsTo.one h
  | cons tg ts ih =>
    intro x y o sk hxL hrem hc
    have hlen : (tg :: ts).length = ts.length + 1 := by simp
    rw [hlen, decCountB] at hc
    cases h1 : (fTarget .s3).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fTarget .s3).spec ts.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fTarget .s3).spec x = some (tg, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fTarget .s3).spec ts.length w.2 = some (ts, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        -- the inner loop dispatches this target
        have hpop : RunsTo clProgram 1
            (cfg .start (QLbl.lst (.ls' .s3 .targets) LPos.loop) x o
              (locI i (sk + (ts.length + 1)) 0 (ts.length + 1) rem 0))
            (cfg .start (QLbl.sw .s3 .tdsp) x o
              (locI i (sk + (ts.length + 1)) 0 ts.length rem 0)) := by
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
            (QLbl.lst (.ls' .s3 .targets) LPos.loop) (QLbl.sw .s3 .tdsp)
            (QLbl.lst (.ls' .s3 .rules) LPos.loop) Ctr.c1 rfl .start x o
            (locI i (sk + (ts.length + 1)) 0 (ts.length + 1) rem 0)
            (List.replicate ts.length ()) (by rw [locI_c1_val]; exact List.replicate_succ ..)
          rw [locI_c1] at h
          exact RunsTo.one h
        have hdsp : RunsTo clProgram 1
            (cfg .start (QLbl.sw .s3 .tdsp) x o
              (locI i (sk + (ts.length + 1)) 0 ts.length rem 0))
            (cfg .start (QLbl.num (.sn' .s3 .lc) NPos.p1) x o
              (locI i (sk + ts.length) 0 ts.length rem 0)) := by
          rw [show sk + (ts.length + 1) = (sk + ts.length) + 1 from by omega]
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
            (QLbl.sw .s3 .tdsp) (QLbl.num (.sn' .s3 .lc) NPos.p1) (QLbl.sw .s3 .tkn1) Ctr.skip
            rfl .start x o (locI i ((sk + ts.length) + 1) 0 ts.length rem 0)
            (List.replicate (sk + ts.length) ())
            (by rw [locI_skip_val]; exact List.replicate_succ ..)
          rw [locI_skip] at h
          exact RunsTo.one h
        have htgt := (fTarget_valid .s3).run tg x w.2 o
          (locI i (sk + ts.length) 0 ts.length rem 0) h1'
          (fun d hd => locI_uses_target .s3 i (sk + ts.length) 0 ts.length rem 0 d hd)
        have hsound : x = (fTarget .s3).enc tg ++ w.2 :=
          (fTarget_valid .s3).sound tg x w.2 h1'
        have hcost : (fTarget .s3).cost tg ≤ 2 * ((fTarget .s3).enc tg).length :=
          (fTarget_valid .s3).cost_le tg
        have hencle : ((fTarget .s3).enc tg).length ≤ L := by
          rw [hsound, List.length_append] at hxL
          omega
        have hw2L : w.2.length ≤ L := by
          rw [hsound, List.length_append] at hxL
          omega
        obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ :=
          ih w.2 y (((fTarget .s3).enc tg).reverse ++ o) sk hw2L hrem h2'
        refine ⟨1 + 1 + (fTarget .s3).cost tg + j2, (fTarget .s3).enc tg ++ c2, ?_, ?_, ?_⟩
        · have hmul : (ts.length + 1) * (2 * L + 3) = ts.length * (2 * L + 3) + (2 * L + 3) :=
            Nat.succ_mul ts.length (2 * L + 3)
          simp only [List.length_cons]
          omega
        · rw [hsound, hsp2, List.append_assoc]
        · have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) htgt) hrun2
          rw [hlen, List.reverse_append, List.append_assoc]
          exact hchain

/-- **Locating a target inside a rule**: the inner loop skips targets until the countdown is
spent, and the target it stops at has its control location read as the key. -/
theorem s3_locateTarget (L i rem : Nat) :
    ∀ (ts : List TargetTuple) (x y o : List Bool) (sk : Nat) (k : Nat ⊕ Nat), x.length ≤ L →
      rem ≤ L → decCountB (fTarget .s3).spec ts.length x = some (ts, y) →
      (ts.map fun tg => (Sum.inl tg.1 : Nat ⊕ Nat))[sk]? = some k →
      ∃ (j : Nat) (c inp : List Bool), j ≤ ts.length * (2 * L + 3) + (2 * L + 5) ∧
        x = c ++ inp ∧
        RunsTo clProgram j
          (cfg .start (QLbl.lst (.ls' .s3 .targets) LPos.loop) x o
            (locI i sk 0 ts.length rem 0))
          (cfg .start (QLbl.sw .s3 .park) inp (c.reverse ++ o)
            (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  intro ts
  induction ts with
  | nil => intro x y o sk k _ _ _ hk; simp at hk
  | cons tg ts ih =>
    intro x y o sk k hxL hrem hc hk
    have hlen : (tg :: ts).length = ts.length + 1 := by simp
    rw [hlen, decCountB] at hc
    have hmul : (ts.length + 1) * (2 * L + 3) = ts.length * (2 * L + 3) + (2 * L + 3) :=
      Nat.succ_mul ts.length (2 * L + 3)
    cases h1 : (fTarget .s3).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fTarget .s3).spec ts.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fTarget .s3).spec x = some (tg, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fTarget .s3).spec ts.length w.2 = some (ts, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        have hpop : RunsTo clProgram 1
            (cfg .start (QLbl.lst (.ls' .s3 .targets) LPos.loop) x o
              (locI i sk 0 (ts.length + 1) rem 0))
            (cfg .start (QLbl.sw .s3 .tdsp) x o (locI i sk 0 ts.length rem 0)) := by
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
            (QLbl.lst (.ls' .s3 .targets) LPos.loop) (QLbl.sw .s3 .tdsp)
            (QLbl.lst (.ls' .s3 .rules) LPos.loop) Ctr.c1 rfl .start x o
            (locI i sk 0 (ts.length + 1) rem 0) (List.replicate ts.length ())
            (by rw [locI_c1_val]; exact List.replicate_succ ..)
          rw [locI_c1] at h
          exact RunsTo.one h
        cases sk with
        | zero =>
          -- this target carries the key
          have hki : k = Sum.inl tg.1 := by
            simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hk
            exact hk.symm
          subst hki
          obtain ⟨m1, hm1⟩ : ∃ m1, x = encNum tg.1 ++ m1 := by
            rw [show (fTarget .s3).spec = prodSpec specNum (fPush .s3).spec from rfl] at h1'
            simp only [prodSpec] at h1'
            cases hq : specNum x with
            | none => simp [hq] at h1'
            | some v =>
              simp only [hq] at h1'
              cases hq2 : (fPush .s3).spec v.2 with
              | none => simp [hq2] at h1'
              | some v2 =>
                simp only [hq2, Option.some.injEq, Prod.mk.injEq] at h1'
                refine ⟨v.2, ?_⟩
                rw [show tg.1 = v.1 from by rw [← h1'.1]]
                exact Grammar.specNum_sound x v.1 v.2 hq
          have hdsp : RunsTo clProgram 1
              (cfg .start (QLbl.sw .s3 .tdsp) x o (locI i 0 0 ts.length rem 0))
              (cfg .start (QLbl.sw .s3 .tkn1) x o (locI i 0 0 ts.length rem 0)) :=
            RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil
              (M := clProgram) (QLbl.sw .s3 .tdsp) (QLbl.num (.sn' .s3 .lc) NPos.p1)
              (QLbl.sw .s3 .tkn1) Ctr.skip rfl .start x o (locI i 0 0 ts.length rem 0) rfl)
          have hread : RunsTo clProgram (2 * tg.1 + 2)
              (cfg .start (QLbl.sw .s3 .tkn1) x o (locI i 0 0 ts.length rem 0))
              (cfg .start (QLbl.sw .s3 .clr1) m1 ((encNum tg.1).reverse ++ o)
                (locI i 0 0 ts.length rem tg.1)) := by
            rw [hm1]
            have h := numCtr_run (M := clProgram) (L1 := QLbl.sw .s3 .tkn1)
              (L2 := QLbl.sw .s3 .tkn2) (cont := QLbl.sw .s3 .clr1) (d := Ctr.key) rfl rfl
              tg.1 m1 o (locI i 0 0 ts.length rem 0)
            have hk0 : locI i 0 0 ts.length rem 0 Ctr.key = ([] : List Unit) := rfl
            rw [hk0, show List.replicate tg.1 () ++ ([] : List Unit)
              = List.replicate tg.1 () from List.append_nil _, locI_key] at h
            exact h
          have hclr1 : RunsTo clProgram (ts.length + 1)
              (cfg .start (QLbl.sw .s3 .clr1) m1 ((encNum tg.1).reverse ++ o)
                (locI i 0 0 ts.length rem tg.1))
              (cfg .start (QLbl.sw .s3 .clr0) m1 ((encNum tg.1).reverse ++ o)
                (locI i 0 0 0 rem tg.1)) := by
            have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
              (L := QLbl.sw .s3 .clr1) (cont := QLbl.sw .s3 .clr0) (d := Ctr.c1) rfl ts.length
              .start m1 ((encNum tg.1).reverse ++ o) (locI i 0 0 ts.length rem tg.1) rfl
            rw [show ([] : List Unit) = List.replicate 0 () from rfl, locI_c1] at h
            exact h
          have hclr0 : RunsTo clProgram (rem + 1)
              (cfg .start (QLbl.sw .s3 .clr0) m1 ((encNum tg.1).reverse ++ o)
                (locI i 0 0 0 rem tg.1))
              (cfg .start (QLbl.sw .s3 .park) m1 ((encNum tg.1).reverse ++ o)
                (loc i 0 0 0 tg.1)) := by
            have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
              (L := QLbl.sw .s3 .clr0) (cont := QLbl.sw .s3 .park) (d := Ctr.c0) rfl rem .start
              m1 ((encNum tg.1).reverse ++ o) (locI i 0 0 0 rem tg.1) rfl
            rw [show ([] : List Unit) = List.replicate 0 () from rfl, locI_c0, locI_loc] at h
            exact h
          have htgle : 2 * tg.1 + 2 ≤ L := by
            rw [hm1, List.length_append, Grammar.length_encNum] at hxL
            omega
          have hpos : ts.length ≤ ts.length * (2 * L + 3) :=
            Nat.le_mul_of_pos_right _ (by omega)
          refine ⟨1 + 1 + (2 * tg.1 + 2) + (ts.length + 1) + (rem + 1), encNum tg.1, m1, ?_,
            hm1, ?_⟩
          · simp only [List.length_cons]
            omega
          · exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) hread)
              hclr1) hclr0
        | succ sk' =>
          -- skip this target
          have hk' : (ts.map fun tg => (Sum.inl tg.1 : Nat ⊕ Nat))[sk']? = some k := by
            simpa using hk
          have hdsp : RunsTo clProgram 1
              (cfg .start (QLbl.sw .s3 .tdsp) x o (locI i (sk' + 1) 0 ts.length rem 0))
              (cfg .start (QLbl.num (.sn' .s3 .lc) NPos.p1) x o
                (locI i sk' 0 ts.length rem 0)) := by
            have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons
              (M := clProgram) (QLbl.sw .s3 .tdsp) (QLbl.num (.sn' .s3 .lc) NPos.p1)
              (QLbl.sw .s3 .tkn1) Ctr.skip rfl .start x o (locI i (sk' + 1) 0 ts.length rem 0)
              (List.replicate sk' ()) (by rw [locI_skip_val]; exact List.replicate_succ ..)
            rw [locI_skip] at h
            exact RunsTo.one h
          have htgt := (fTarget_valid .s3).run tg x w.2 o (locI i sk' 0 ts.length rem 0) h1'
            (fun d hd => locI_uses_target .s3 i sk' 0 ts.length rem 0 d hd)
          have hsound : x = (fTarget .s3).enc tg ++ w.2 :=
            (fTarget_valid .s3).sound tg x w.2 h1'
          have hcost : (fTarget .s3).cost tg ≤ 2 * ((fTarget .s3).enc tg).length :=
            (fTarget_valid .s3).cost_le tg
          have hencle : ((fTarget .s3).enc tg).length ≤ L := by
            rw [hsound, List.length_append] at hxL
            omega
          have hw2L : w.2.length ≤ L := by
            rw [hsound, List.length_append] at hxL
            omega
          obtain ⟨j2, c2, inp, hj2, hsp2, hrun2⟩ :=
            ih w.2 y (((fTarget .s3).enc tg).reverse ++ o) sk' k hw2L hrem h2' hk'
          refine ⟨1 + 1 + (fTarget .s3).cost tg + j2, (fTarget .s3).enc tg ++ c2, inp, ?_, ?_,
            ?_⟩
          · simp only [List.length_cons]
            omega
          · rw [hsound, hsp2, List.append_assoc]
          · have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) htgt) hrun2
            rw [List.reverse_append, List.append_assoc]
            exact hchain

/-- The traversal's prefix inside a rule, on the third sweep: the source and popped symbol are
read plainly and the targets' count is loaded onto the inner counter. -/
theorem s3_rulePrefix (L : Nat) (r : RuleTuple) (x x' o : List Bool) (sk rem i : Nat)
    (hxL : x.length ≤ L) (hspec : (fRule .s3).spec x = some (r, x')) :
    ∃ (m3 : List Bool) (cpre : List Bool), x = cpre ++ m3 ∧
      2 * r.2.2.length + 2 ≤ L ∧
      decCountB (fTarget .s3).spec r.2.2.length m3 = some (r.2.2, x') ∧
      RunsTo clProgram ((2 * r.1 + 2) + (2 * r.2.1 + 2) + (2 * r.2.2.length + 2))
        (cfg .start (QLbl.num (.sn' .s3 .rs) NPos.p1) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.lst (.ls' .s3 .targets) LPos.loop) m3 (cpre.reverse ++ o)
          (locI i sk 0 r.2.2.length rem 0)) := by
  obtain ⟨m1, m2, m3, hs1, hb1, hs2, hb2, hb3, hdc⟩ := rule_targets (r := r) (x := x) (x' := x')
    (by rw [show fQRule.spec = (fRule .s3).spec from rfl]; exact hspec)
  have hsrcField : Valid clProgram (unaryF (QLbl.num (.sn' .s3 .rs) NPos.p1)
      (QLbl.num (.sn' .s3 .rp) NPos.p1)) :=
    Grammar.unaryF_valid (QLbl.num (.sn' .s3 .rs) NPos.p1) (QLbl.num (.sn' .s3 .rs) NPos.p2)
      (QLbl.num (.sn' .s3 .rp) NPos.p1) rfl rfl
  have hpopField : Valid clProgram (unaryF (QLbl.num (.sn' .s3 .rp) NPos.p1)
      (QLbl.lst (.ls' .s3 .targets) LPos.l1)) :=
    Grammar.unaryF_valid (QLbl.num (.sn' .s3 .rp) NPos.p1) (QLbl.num (.sn' .s3 .rp) NPos.p2)
      (QLbl.lst (.ls' .s3 .targets) LPos.l1) rfl rfl
  have hsrc : RunsTo clProgram (2 * r.1 + 2)
      (cfg .start (QLbl.num (.sn' .s3 .rs) NPos.p1) x o (loc i sk 0 rem 0))
      (cfg .start (QLbl.num (.sn' .s3 .rp) NPos.p1) m1 ((encNum r.1).reverse ++ o)
        (loc i sk 0 rem 0)) :=
    hsrcField.run r.1 x m1 o (loc i sk 0 rem 0) hs1 (fun d hd => by
      simp [unaryF, usesNone] at hd)
  have hpop : RunsTo clProgram (2 * r.2.1 + 2)
      (cfg .start (QLbl.num (.sn' .s3 .rp) NPos.p1) m1 ((encNum r.1).reverse ++ o)
        (loc i sk 0 rem 0))
      (cfg .start (QLbl.lst (.ls' .s3 .targets) LPos.l1) m2
        ((encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o)) (loc i sk 0 rem 0)) :=
    hpopField.run r.2.1 m1 m2 ((encNum r.1).reverse ++ o) (loc i sk 0 rem 0) hs2
      (fun d hd => by simp [unaryF, usesNone] at hd)
  have hpref : RunsTo clProgram (2 * r.2.2.length + 2)
      (cfg .start (QLbl.lst (.ls' .s3 .targets) LPos.l1) m2
        ((encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o)) (loc i sk 0 rem 0))
      (cfg .start (QLbl.lst (.ls' .s3 .targets) LPos.loop) m3
        ((encNum r.2.2.length).reverse ++
          ((encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o)))
        (locI i sk 0 r.2.2.length rem 0)) := by
    rw [hb3]
    have h := numCtr_run (M := clProgram) (L1 := QLbl.lst (.ls' .s3 .targets) LPos.l1)
      (L2 := QLbl.lst (.ls' .s3 .targets) LPos.l2)
      (cont := QLbl.lst (.ls' .s3 .targets) LPos.loop) (d := Ctr.c1) rfl rfl r.2.2.length m3
      ((encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o)) (loc i sk 0 rem 0)
    have hc : loc i sk 0 rem 0 Ctr.c1 = ([] : List Unit) := rfl
    rw [hc, show List.replicate r.2.2.length () ++ ([] : List Unit)
      = List.replicate r.2.2.length () from List.append_nil _, loc_c1] at h
    exact h
  refine ⟨m3, encNum r.1 ++ (encNum r.2.1 ++ encNum r.2.2.length), ?_, ?_, hdc, ?_⟩
  · rw [hb1, hb2, hb3, List.append_assoc, List.append_assoc]
  · rw [hb1, hb2, hb3, List.length_append, List.length_append, List.length_append,
      Grammar.length_encNum, Grammar.length_encNum, Grammar.length_encNum] at hxL
    omega
  · have hchain := RunsTo.trans (RunsTo.trans hsrc hpop) hpref
    have hout : (encNum r.2.2.length).reverse ++
        ((encNum r.2.1).reverse ++ ((encNum r.1).reverse ++ o))
        = (encNum r.1 ++ (encNum r.2.1 ++ encNum r.2.2.length)).reverse ++ o := by
      simp only [List.reverse_append, List.append_assoc]
    rw [hout] at hchain
    exact hchain

/-- Skipping a rule, on the third sweep: its targets are read one by one, each spending a tick
of the **global** skip countdown. -/
theorem s3_skip (L : Nat) (r : RuleTuple) (x x' o : List Bool) (sk rem i : Nat)
    (hxL : x.length ≤ L) (hrem : rem ≤ L) (hspec : (fRule .s3).spec x = some (r, x')) :
    ∃ (j : Nat) (c : List Bool), j ≤ L * (2 * L + 3) + (4 * L + 5) ∧ x = c ++ x' ∧
      RunsTo clProgram j
        (cfg .start (QLbl.num (.sn' .s3 .rs) NPos.p1) x o
          (loc i (sk + (locKeys r).length) 0 rem 0))
        (cfg .start (QLbl.lst (.ls' .s3 .rules) LPos.loop) x' (c.reverse ++ o)
          (loc i sk 0 rem 0)) := by
  obtain ⟨m3, cpre, hb, htsle, hdc, hrun1⟩ :=
    s3_rulePrefix L r x x' o (sk + (locKeys r).length) rem i hxL hspec
  have hkeys : (locKeys r).length = r.2.2.length := by
    rw [locKeys, List.length_map]
  rw [hkeys] at hrun1
  have hm3L : m3.length ≤ L := by
    rw [hb, List.length_append] at hxL
    omega
  obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ :=
    s3_skipTargets L i rem r.2.2 m3 x' (cpre.reverse ++ o) sk hm3L hrem hdc
  have hle1 : 2 * r.1 + 2 ≤ L := by
    have h := src_bits r
    have h2 : (fQRule.enc r).length ≤ L := by
      have h3 : x = fQRule.enc r ++ x' := fQRule_valid.sound r x x' hspec
      rw [h3, List.length_append] at hxL
      omega
    omega
  have hle2 : 2 * r.2.1 + 2 ≤ L := by
    have h := pop_bits r
    have h2 : (fQRule.enc r).length ≤ L := by
      have h3 : x = fQRule.enc r ++ x' := fQRule_valid.sound r x x' hspec
      rw [h3, List.length_append] at hxL
      omega
    omega
  have htsl : r.2.2.length ≤ L := by omega
  have hpos : r.2.2.length * (2 * L + 3) ≤ L * (2 * L + 3) :=
    Nat.mul_le_mul_right _ htsl
  rw [hkeys]
  refine ⟨(2 * r.1 + 2) + (2 * r.2.1 + 2) + (2 * r.2.2.length + 2) + j2, cpre ++ c2, by omega,
    by rw [hb, hsp2, List.append_assoc], ?_⟩
  have hchain := RunsTo.trans hrun1 hrun2
  rw [List.reverse_append, List.append_assoc]
  exact hchain

/-- Reading a target's control location as the key, on the third sweep. -/
theorem s3_tee (L : Nat) (r : RuleTuple) (x x' o : List Bool) (sk rem i : Nat)
    (k : Nat ⊕ Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fRule .s3).spec x = some (r, x')) (hki : (locKeys r)[sk]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ L * (2 * L + 3) + (6 * L + 11) ∧ x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.num (.sn' .s3 .rs) NPos.p1) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.sw .s3 .park) inp (c.reverse ++ o)
          (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  obtain ⟨m3, cpre, hb, htsle, hdc, hrun1⟩ := s3_rulePrefix L r x x' o sk rem i hxL hspec
  have hm3L : m3.length ≤ L := by
    rw [hb, List.length_append] at hxL
    omega
  obtain ⟨j2, c2, inp, hj2, hsp2, hrun2⟩ :=
    s3_locateTarget L i rem r.2.2 m3 x' (cpre.reverse ++ o) sk k hm3L hrem hdc
      (by rw [show (r.2.2.map fun tg => (Sum.inl tg.1 : Nat ⊕ Nat)) = locKeys r from rfl];
          exact hki)
  have hle1 : 2 * r.1 + 2 ≤ L := by
    have h := src_bits r
    have h3 : x = fQRule.enc r ++ x' := fQRule_valid.sound r x x' hspec
    rw [h3, List.length_append] at hxL
    omega
  have hle2 : 2 * r.2.1 + 2 ≤ L := by
    have h := pop_bits r
    have h3 : x = fQRule.enc r ++ x' := fQRule_valid.sound r x x' hspec
    rw [h3, List.length_append] at hxL
    omega
  have hpos : r.2.2.length * (2 * L + 3) ≤ L * (2 * L + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨(2 * r.1 + 2) + (2 * r.2.1 + 2) + (2 * r.2.2.length + 2) + j2, cpre ++ c2, inp,
    by omega, by rw [hb, hsp2, List.append_assoc], ?_⟩
  have hchain := RunsTo.trans hrun1 hrun2
  rw [List.reverse_append, List.append_assoc]
  exact hchain

/-- Every key a sweep over the rules' targets checks is bounded by the input length. -/
theorem locKeys_le {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (k : Nat ⊕ Nat) (hk : k ∈ t.2.2.1.flatMap locKeys) : idxOf k ≤ bs.length := by
  obtain ⟨r, hr, hmem⟩ := List.mem_flatMap.1 hk
  obtain ⟨tg, htg, hval⟩ := List.mem_map.1 (by rw [locKeys] at hmem; exact hmem)
  have h1 := rules_bits h r hr
  have h2 := tgt_bits r tg htg
  rw [← hval]
  show tg.1 ≤ bs.length
  omega

/-- And there are no more of them than the encoding has bits. -/
theorem locKeys_len_le {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    (t.2.2.1.flatMap locKeys).length ≤ bs.length := by
  obtain ⟨j1, cA, x, y, hj1, hbsA, hrl, hdc, hrun1⟩ := clPassA .s3 h 0 0 []
  have hsound : x = t.2.2.1.flatMap (fRule .s3).enc ++ y :=
    Silmaril.Proofs.Computability.Pds.Grammar.decCountB_sound fQRule.spec fQRule.enc
      (fun a bs' rest' hh => fQRule_valid.sound a bs' rest' hh) t.2.2.1.length x t.2.2.1 y hdc
  have hflat : (t.2.2.1.flatMap locKeys).length
      ≤ (t.2.2.1.flatMap (fRule .s3).enc).length := by
    clear hsound hdc hrun1 hbsA hj1
    induction t.2.2.1 with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
      have h1 : (locKeys r).length ≤ ((fRule .s3).enc r).length := by
        have h2 : ((fRule .s3).enc r).length = (fQRule.enc r).length := rfl
        have h3 : (fQRule.enc r).length
            = (encNum r.1).length
              + ((encNum r.2.1).length + (encListB encTargetB r.2.2).length) := by
          show (encNum r.1 ++ (encNum r.2.1 ++ encListB encTargetB r.2.2)).length = _
          simp only [List.length_append]
        have h4 : (encListB encTargetB r.2.2).length
            = (encNum r.2.2.length).length + (r.2.2.flatMap encTargetB).length := by
          show (encNum r.2.2.length ++ r.2.2.flatMap encTargetB).length = _
          simp only [List.length_append]
        have h5 : r.2.2.length ≤ (r.2.2.flatMap encTargetB).length :=
          len_le_flat encTargetB (fun tg => by
            show 1 ≤ (encNum tg.1 ++ encListB encNum tg.2).length
            rw [List.length_append, Grammar.length_encNum]
            omega) r.2.2
        rw [locKeys, List.length_map, h2, h3, h4]
        omega
      omega
  have h2 : bs.length = cA.length + x.length := by rw [hbsA, List.length_append]
  have h3 : x.length = (t.2.2.1.flatMap (fRule .s3).enc).length + y.length := by
    rw [hsound, List.length_append]
  omega

/-- **The third sweep is a pass**: it decides that every target of every rule has a declared
control location. -/
theorem pass3 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s3 .states) LPos.l1)
      (QLbl.lst (.ls' .s4 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.1.flatMap locKeys).all fun k => decide (k ∈ t.1)) := by
  obtain ⟨r1, hdec⟩ := statesTable h
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hbs2 := bs_pos h
  have hp := Table.sweep_pass sw3 sw3_ok (tblStates_ok .s3 (by decide)) bs []
    bs r1 t.1 0 (by rw [List.nil_append]) hdec
    (fun i ki ti => by
      rw [List.reverse_nil]
      exact RunsTo.refl clProgram _)
    hasle hitems (clLoc bs.length) (bs.length + 2) le_rfl (t.2.2.1.flatMap locKeys)
    (fun k => decide (k ∈ t.1)) (locKeys_len_le h) (locKeys_le h)
    (fun i k hmem hok => by
      obtain ⟨r, hr, hmm⟩ := List.mem_flatMap.1 hmem
      refine goodPlain sw3 bs rfl rfl i k _ ((hits_states t k).2 hok) ?_ ?_
      · have := Silmaril.Proofs.Computability.Pds.Work.countHits_le (idxOf k) (tagOf k) idxOf
          tagOf t.1
        omega
      · rw [locKeys_tag r k hmm]
        omega)
    (fun i k hmem hok => by
      refine badPlain sw3 bs rfl rfl i k _ ?_
      by_contra hne
      have := (hits_states t k).1 (by omega)
      rw [hok] at this
      simp at this)
    (fun i k hki =>
      clLocate .s3 .rules t.2.2.1 (fRule .s3).spec locKeys
        (QLbl.num (.sn' .s3 .rs) NPos.p1) (QLbl.sw .s3 .park)
        (bs.length * (2 * bs.length + 3) + (4 * bs.length + 5))
        (bs.length * (2 * bs.length + 3) + (6 * bs.length + 11)) (4 * bs.length + 2)
        (by
          rw [clStep]
          have h3 : bs.length * (2 * bs.length + 3)
              = bs.length * (2 * bs.length + 2) + bs.length := by
            rw [show 2 * bs.length + 3 = (2 * bs.length + 2) + 1 from by omega,
              Nat.mul_add, Nat.mul_one]
          have h'' : (bs.length + 1) * (2 * bs.length + 2)
              = bs.length * (2 * bs.length + 2) + (2 * bs.length + 2) :=
            Nat.succ_mul bs.length (2 * bs.length + 2)
          omega)
        (by
          rw [clStep]
          have h3 : bs.length * (2 * bs.length + 3)
              = bs.length * (2 * bs.length + 2) + bs.length := by
            rw [show 2 * bs.length + 3 = (2 * bs.length + 2) + 1 from by omega,
              Nat.mul_add, Nat.mul_one]
          have h'' : (bs.length + 1) * (2 * bs.length + 2)
              = bs.length * (2 * bs.length + 2) + (2 * bs.length + 2) :=
            Nat.succ_mul bs.length (2 * bs.length + 2)
          omega)
        (by rw [clStep]; omega) rfl (clPrefixRules .s3 h rfl)
        (fun r x x' o sk rem i hxL hrem hspec' =>
          s3_skip bs.length r x x' o sk rem i hxL hrem hspec')
        (fun r x x' o sk rem i k hxL hrem hspec' hki' =>
          s3_tee bs.length r x x' o sk rem i k hxL hrem hspec' hki')
        i k hki)
    (clExhaust .s3 .rules t.2.2.1 (fRule .s3).spec locKeys
      (QLbl.num (.sn' .s3 .rs) NPos.p1)
      (bs.length * (2 * bs.length + 3) + (4 * bs.length + 5)) (4 * bs.length + 2)
      (by
        rw [clStep]
        have h3 : bs.length * (2 * bs.length + 3)
            = bs.length * (2 * bs.length + 2) + bs.length := by
          rw [show 2 * bs.length + 3 = (2 * bs.length + 2) + 1 from by omega,
            Nat.mul_add, Nat.mul_one]
        have h'' : (bs.length + 1) * (2 * bs.length + 2)
            = bs.length * (2 * bs.length + 2) + (2 * bs.length + 2) :=
          Nat.succ_mul bs.length (2 * bs.length + 2)
        omega)
      (by rw [clStep]; omega) rfl (clPrefixRules .s3 h rfl)
      (fun r x x' o sk rem i hxL hrem hspec' =>
        s3_skip bs.length r x x' o sk rem i hxL hrem hspec'))
  have hp2 : Pass clProgram bs (QLbl.lst (.ls' .s3 .states) LPos.l1)
      (QLbl.lst (.ls' .s4 .states) LPos.l1)
      (((t.2.2.1.flatMap locKeys).length + 1) *
        (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4)))
      ((t.2.2.1.flatMap locKeys).all fun k => decide (k ∈ t.1)) := hp
  refine Table.Pass.mono hp2 ?_
  have hmul : ((t.2.2.1.flatMap locKeys).length + 1) *
      (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4))
      ≤ (bs.length + 1) * (clRound bs.length + (3 * bs.length + 4)) := by
    refine Nat.mul_le_mul (by
      have := locKeys_len_le h
      omega) ?_
    rw [clRound, swRound, swRound]
    omega
  rw [clSweep]
  omega

/-! ## The edge sweeps' traversal

The prefix now reaches the **edges** list: the declared states, the letters and the whole rules
list are read by compiled fields, and the edges' count is loaded. -/

theorem locT_uses_rules (s : Sweep) (i sk bk key tag : Nat) (d : Ctr)
    (hd : (fRules s).uses d = true) : locT i sk bk 0 key tag d = [] := by
  revert hd
  cases d <;>
    simp [locT, wst, rsts, rstsI, Clause.fRules, Clause.fRule, Clause.fTargets, Clause.fTarget,
      fListAt, fNumAt, prodF, listF, unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem locT_uses_states (s : Sweep) (i sk bk key tag : Nat) (d : Ctr)
    (hd : (fStates s).uses d = true) : locT i sk bk 0 key tag d = [] := by
  revert hd
  cases d <;>
    simp [locT, wst, rsts, rstsI, Clause.fStates, Clause.fState, fListAt, fStateAt, fNumAt,
      tagF, listF, unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem locT_uses_letters (s : Sweep) (i sk bk key tag : Nat) (d : Ctr)
    (hd : (fLetters s).uses d = true) : locT i sk bk 0 key tag d = [] := by
  revert hd
  cases d <;>
    simp [locT, wst, rsts, rstsI, Clause.fLetters, fListAt, fNumAt, listF, unaryF, usesAdd,
      usesNone, lstCtr]

theorem locT_uses_edge (s : Sweep) (i sk bk rem key tag : Nat) (d : Ctr)
    (hd : (fEdge s).uses d = true) : locT i sk bk rem key tag d = [] := by
  revert hd
  cases d <;>
    simp [locT, wst, rsts, rstsI, Clause.fEdge, Clause.fESource, Clause.fEObs, Clause.fEOb,
      fListAt, fStateAt, fNumAt, prodF, tagF, listF, unaryF, usesOr, usesAdd, usesNone, lstCtr]

/-- What the first four fields read, from the fact that the whole query was read. -/
theorem query_edges {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) :
    ∃ b1 b2 b3 b4, fQStates.spec bs = some (t.1, b1) ∧ fQLetters.spec b1 = some (t.2.1, b2) ∧
      fQRules.spec b2 = some (t.2.2.1, b3) ∧ fQEdges.spec b3 = some (t.2.2.2.1, b4) := by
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
                have ht4 : t.2.2.2.1 = u4.1 := by rw [← h.1]
                refine ⟨u1.2, u2.2, u3.2, u4.2, ?_, ?_, ?_, ?_⟩
                · rw [ht1]
                · rw [ht2]
                  exact h2
                · rw [ht3]
                  exact h3
                · rw [ht4]
                  exact h4

/-- **The edge sweeps' traversal prefix**: the states, the letters and all the rules are read
by compiled fields, and the edges' count is loaded onto the subject list's counter. -/
theorem clPrefixEdges (s : Sweep) (hs1 : s ≠ .s1) (hs2 : s ≠ .s2) (hs3 : s ≠ .s3)
    (hexit : (fRules s).exit = QLbl.lst (.ls' s .edges) LPos.l1)
    {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) (hL : bs.length = L)
    (i sk : Nat) :
    ∃ (j : Nat) (c x y : List Bool),
      j ≤ 6 * L + 2 ∧ bs = c ++ x ∧ t.2.2.2.1.length ≤ L ∧ x.length ≤ L ∧
      decCountB (fEdge s).spec t.2.2.2.1.length x = some (t.2.2.2.1, y) ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs [] (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x (c.reverse ++ [])
          (loc i sk 0 t.2.2.2.1.length 0)) := by
  obtain ⟨b1, b2, b3, b4, hs1', hs2', hs3', hs4'⟩ := query_edges h
  have hsound1 : bs = (fStates s).enc t.1 ++ b1 := (fStates_valid s).sound t.1 bs b1 hs1'
  have hsound2 : b1 = (fLetters s).enc t.2.1 ++ b2 := (fLetters_valid s).sound t.2.1 b1 b2 hs2'
  have hsound3 : b2 = (fRules s).enc t.2.2.1 ++ b3 :=
    (fRules_valid s hs1 hs2 hs3).sound t.2.2.1 b2 b3 hs3'
  have hr1 := (fStates_valid s).run t.1 bs b1 [] (loc i sk 0 0 0) hs1'
    (fun d hd => locT_uses_states s i sk 0 0 0 d hd)
  have hr2 := (fLetters_valid s).run t.2.1 b1 b2 (((fStates s).enc t.1).reverse ++ [])
    (loc i sk 0 0 0) hs2' (fun d hd => locT_uses_letters s i sk 0 0 0 d hd)
  have hr3 := (fRules_valid s hs1 hs2 hs3).run t.2.2.1 b2 b3
    (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ []))
    (loc i sk 0 0 0) hs3' (fun d hd => locT_uses_rules s i sk 0 0 0 d hd)
  rw [hexit] at hr3
  rw [show fQEdges.spec = decListB fQEdge.spec from rfl, decListB] at hs4'
  cases hn : Stage.decNatBits b3 with
  | none => simp [hn] at hs4'
  | some v =>
    simp only [hn] at hs4'
    have hlen : t.2.2.2.1.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length fQEdge.spec v.1 v.2 _ _ hs4'
    have hb3 : b3 = encNum v.1 ++ v.2 := Grammar.specNum_sound b3 v.1 v.2 hn
    have hpref : RunsTo clProgram (2 * v.1 + 2)
        (cfg .start (QLbl.lst (.ls' s .edges) LPos.l1) b3
          (((fRules s).enc t.2.2.1).reverse ++
            (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ [])))
          (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) v.2
          ((encNum v.1).reverse ++
            (((fRules s).enc t.2.2.1).reverse ++
              (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ []))))
          (loc i sk 0 v.1 0)) := by
      rw [hb3]
      have h' := numCtr_run (M := clProgram) (L1 := QLbl.lst (.ls' s .edges) LPos.l1)
        (L2 := QLbl.lst (.ls' s .edges) LPos.l2)
        (cont := QLbl.lst (.ls' s .edges) LPos.loop) (d := Ctr.c0) rfl (by cases s <;> rfl) v.1
        v.2 (((fRules s).enc t.2.2.1).reverse ++
          (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ [])))
        (loc i sk 0 0 0)
      have hc : loc i sk 0 0 0 Ctr.c0 = ([] : List Unit) := rfl
      rw [hc, show List.replicate v.1 () ++ ([] : List Unit)
        = List.replicate v.1 () from List.append_nil _, loc_c0] at h'
      exact h'
    have hl1 : bs.length = ((fStates s).enc t.1).length + b1.length := by
      rw [hsound1, List.length_append]
    have hl2 : b1.length = ((fLetters s).enc t.2.1).length + b2.length := by
      rw [hsound2, List.length_append]
    have hl3 : b2.length = ((fRules s).enc t.2.2.1).length + b3.length := by
      rw [hsound3, List.length_append]
    have hl4 : b3.length = 2 * v.1 + 2 + v.2.length := by
      rw [hb3, List.length_append, Grammar.length_encNum]
    have hc1 : (fStates s).cost t.1 ≤ 2 * ((fStates s).enc t.1).length :=
      (fStates_valid s).cost_le t.1
    have hc2 : (fLetters s).cost t.2.1 ≤ 2 * ((fLetters s).enc t.2.1).length :=
      (fLetters_valid s).cost_le t.2.1
    have hc3 : (fRules s).cost t.2.2.1 ≤ 2 * ((fRules s).enc t.2.2.1).length :=
      (fRules_valid s hs1 hs2 hs3).cost_le t.2.2.1
    refine ⟨(fStates s).cost t.1 + (fLetters s).cost t.2.1 + (fRules s).cost t.2.2.1
        + (2 * v.1 + 2),
      (fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++ ((fRules s).enc t.2.2.1 ++ encNum v.1)),
      v.2, b4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hL]
      omega
    · rw [hsound1, hsound2, hsound3, hb3]
      simp only [List.append_assoc]
    · rw [← hL, hlen]
      omega
    · rw [← hL]
      omega
    · rw [hlen]
      exact hs4'
    · rw [hlen]
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans hr1 hr2) hr3) hpref
      have hout : (encNum v.1).reverse ++
          (((fRules s).enc t.2.2.1).reverse ++
            (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ [])))
          = ((fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++
              ((fRules s).enc t.2.2.1 ++ encNum v.1))).reverse ++ [] := by
        simp only [List.reverse_append, List.append_assoc, List.append_nil]
      rw [hout] at hchain
      exact hchain

/-! ## The edges' own fields, as specifications and bits -/

/-- An edge's three fields. -/
theorem edge_parts (s : Sweep) {e : EdgeTuple} {x x' : List Bool}
    (hspec : (fEdge s).spec x = some (e, x')) :
    ∃ m1 m2, (fESource s).spec x = some (e.1, m1) ∧ x = encStateB e.1 ++ m1 ∧
      specNum m1 = some (e.2.1, m2) ∧ m1 = encNum e.2.1 ++ m2 ∧
      (fEObs s).spec m2 = some (e.2.2, x') := by
  rw [show (fEdge s).spec
      = prodSpec (fESource s).spec (prodSpec specNum (fEObs s).spec) from rfl] at hspec
  simp only [prodSpec] at hspec
  cases h1 : (fESource s).spec x with
  | none => simp [h1] at hspec
  | some v1 =>
    simp only [h1] at hspec
    cases h2 : specNum v1.2 with
    | none => simp [h2] at hspec
    | some v2 =>
      simp only [h2] at hspec
      cases h3 : (fEObs s).spec v2.2 with
      | none => simp [h3] at hspec
      | some v3 =>
        simp only [h3, Option.some.injEq, Prod.mk.injEq] at hspec
        have he1 : e.1 = v1.1 := by rw [← hspec.1]
        have he2 : e.2.1 = v2.1 := by rw [← hspec.1]
        have he3 : e.2.2 = v3.1 := by rw [← hspec.1]
        have hx : v3.2 = x' := hspec.2
        refine ⟨v1.2, v2.2, by rw [he1], ?_, by rw [he2]; exact h2, ?_, ?_⟩
        · rw [he1]
          exact (fESource_valid s).sound v1.1 x v1.2 h1
        · rw [he2]
          exact Grammar.specNum_sound v1.2 v2.1 v2.2 h2
        · rw [he3, ← hx]
          exact h3

/-- An edge's source state's bits, and its letter's, are bounded by the input length. -/
theorem edge_bits {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∀ e ∈ t.2.2.2.1, (fQEdge.enc e).length ≤ bs.length := by
  intro e he
  obtain ⟨j1, cA, x, y, hj1, hbsA, hel, hxL, hdc, hrun1⟩ :=
    clPrefixEdges .s4 (by decide) (by decide) (by decide) rfl h rfl 0 0
  have hsound : x = t.2.2.2.1.flatMap (fEdge .s4).enc ++ y :=
    Silmaril.Proofs.Computability.Pds.Grammar.decCountB_sound fQEdge.spec fQEdge.enc
      (fun a bs' rest' hh => fQEdge_valid.sound a bs' rest' hh) t.2.2.2.1.length x t.2.2.2.1 y
      hdc
  have h1 := flat_len_le (fEdge .s4).enc t.2.2.2.1 e he
  have h2 : bs.length = cA.length + x.length := by rw [hbsA, List.length_append]
  have h3 : x.length = (t.2.2.2.1.flatMap (fEdge .s4).enc).length + y.length := by
    rw [hsound, List.length_append]
  have h4 : (fQEdge.enc e).length = ((fEdge .s4).enc e).length := rfl
  omega

theorem esrc_bits (e : EdgeTuple) : 2 * idxOf e.1 + 4 ≤ (fQEdge.enc e).length := by
  have h : (fQEdge.enc e).length
      = (encStateB e.1).length + ((encNum e.2.1).length + (encListB encStateB e.2.2).length) := by
    show (encStateB e.1 ++ (encNum e.2.1 ++ encListB encStateB e.2.2)).length = _
    simp only [List.length_append]
  have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB e.1
  rw [h]
  omega

theorem elet_bits (e : EdgeTuple) : 2 * e.2.1 + 2 ≤ (fQEdge.enc e).length := by
  have h : (fQEdge.enc e).length
      = (encStateB e.1).length + ((encNum e.2.1).length + (encListB encStateB e.2.2).length) := by
    show (encStateB e.1 ++ (encNum e.2.1 ++ encListB encStateB e.2.2)).length = _
    simp only [List.length_append]
  rw [h, Grammar.length_encNum]
  omega

theorem eob_bits (e : EdgeTuple) (x : Nat ⊕ Nat) (hx : x ∈ e.2.2) :
    2 * idxOf x + 4 ≤ (fQEdge.enc e).length := by
  have h : (fQEdge.enc e).length
      = (encStateB e.1).length + ((encNum e.2.1).length + (encListB encStateB e.2.2).length) := by
    show (encStateB e.1 ++ (encNum e.2.1 ++ encListB encStateB e.2.2)).length = _
    simp only [List.length_append]
  have h2 : (encListB encStateB e.2.2).length
      = (encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length := by
    show (encNum e.2.2.length ++ e.2.2.flatMap encStateB).length = _
    simp only [List.length_append]
  have h3 := flat_len_le encStateB e.2.2 x hx
  have h4 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB x
  rw [h, h2]
  omega

/-! ## The fourth sweep: every edge's source is a declared state

The key is a **serialized state**, read with the tallying state field, so its tag is on
`keyTag` and a control root is a different key from an auxiliary state with the same index. -/

/-- Skipping an edge, on the sweeps that dispatch at the edges list. -/
theorem skipEdge (s : Sweep) (hs : s ≠ .s6) (L : Nat)
    (hdsp0 : clProgram (QLbl.sw s .dsp)
      = loopCtr .skip (QLbl.tag (.st' s .es) NPos.p1) (QLbl.sw s .kt1))
    (e : EdgeTuple) (x x' o : List Bool) (sk rem i : Nat) (hxL : x.length ≤ L) (_hrem : rem ≤ L)
    (hspec : (fEdge s).spec x = some (e, x')) :
    ∃ (j : Nat) (c : List Bool), j ≤ 2 * L + 1 ∧ x = c ++ x' ∧ RunsTo clProgram j
      (cfg .start (QLbl.sw s .dsp) x o (loc i (sk + 1) 0 rem 0))
      (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x' (c.reverse ++ o)
        (loc i sk 0 rem 0)) := by
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw s .dsp) x o (loc i (sk + 1) 0 rem 0))
      (cfg .start (QLbl.tag (.st' s .es) NPos.p1) x o (loc i sk 0 rem 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw s .dsp) (QLbl.tag (.st' s .es) NPos.p1) (QLbl.sw s .kt1) Ctr.skip hdsp0
      .start x o (loc i (sk + 1) 0 rem 0) (List.replicate sk ())
      (by rw [loc_skip_val]; exact List.replicate_succ ..)
    rw [loc_skip] at h
    exact RunsTo.one h
  have hedge := (fEdge_valid s hs).run e x x' o (loc i sk 0 rem 0) hspec
    (fun d hd => locT_uses_edge s i sk 0 rem 0 0 d hd)
  have hsound : x = (fEdge s).enc e ++ x' := (fEdge_valid s hs).sound e x x' hspec
  have hcost : (fEdge s).cost e ≤ 2 * ((fEdge s).enc e).length := (fEdge_valid s hs).cost_le e
  have hlen : ((fEdge s).enc e).length ≤ L := by
    rw [hsound, List.length_append] at hxL
    omega
  exact ⟨1 + (fEdge s).cost e, (fEdge s).enc e, by omega, hsound, RunsTo.trans hdsp hedge⟩

/-- Reading an edge's source state as a **tagged** key. -/
theorem teeESrc (L : Nat) (e : EdgeTuple) (x x' o : List Bool) (sk rem i : Nat)
    (k : Nat ⊕ Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fEdge .s4).spec x = some (e, x')) (hki : (esrcKeys e)[sk]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ 2 * L + 6 ∧ x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.sw .s4 .dsp) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.sw .s4 .park) inp (c.reverse ++ o)
          (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  have hsk : sk = 0 := by
    by_contra hne
    simp only [esrcKeys] at hki
    rw [List.getElem?_eq_none (by simp; omega)] at hki
    simp at hki
  subst hsk
  have hkey : k = e.1 := by
    simp only [esrcKeys, List.getElem?_cons_zero, Option.some.injEq] at hki
    exact hki.symm
  subst hkey
  obtain ⟨m1, m2, hs1, hb1, hs2, hb2, hs3⟩ := edge_parts .s4 hspec
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw .s4 .dsp) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s4 .kt1) x o (loc i 0 0 rem 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s4 .dsp) (QLbl.tag (.st' .s4 .es) NPos.p1) (QLbl.sw .s4 .kt1) Ctr.skip rfl
      .start x o (loc i 0 0 rem 0) rfl)
  have hread : RunsTo clProgram (2 * idxOf e.1 + 4)
      (cfg .start (QLbl.sw .s4 .kt1) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s4 .clr0) m1 ((encStateB e.1).reverse ++ o)
        (locT i 0 0 rem (idxOf e.1) (tagOf e.1))) := by
    rw [hb1]
    have h := Silmaril.Proofs.Computability.Pds.Work.stateTally_run (M := clProgram)
      (T1 := QLbl.sw .s4 .kt1) (T2 := QLbl.sw .s4 .kt2) (N1 := QLbl.sw .s4 .kn1)
      (N2 := QLbl.sw .s4 .kn2) (cont := QLbl.sw .s4 .clr0) (dTag := Ctr.keyTag)
      (dNum := Ctr.key) rfl rfl rfl rfl (by decide) e.1 m1 o (locT i 0 0 rem 0 0)
    have e1 : locT i 0 0 rem 0 0 Ctr.keyTag = ([] : List Unit) := rfl
    have e2 : locT i 0 0 rem 0 0 Ctr.key = ([] : List Unit) := rfl
    rw [e1, e2, List.append_nil, List.append_nil, locT_keyTag, locT_key] at h
    exact h
  have hclr : RunsTo clProgram (rem + 1)
      (cfg .start (QLbl.sw .s4 .clr0) m1 ((encStateB e.1).reverse ++ o)
        (locT i 0 0 rem (idxOf e.1) (tagOf e.1)))
      (cfg .start (QLbl.sw .s4 .park) m1 ((encStateB e.1).reverse ++ o)
        (locT i 0 0 0 (idxOf e.1) (tagOf e.1))) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s4 .clr0) (cont := QLbl.sw .s4 .park) (d := Ctr.c0) rfl rem .start m1
      ((encStateB e.1).reverse ++ o) (locT i 0 0 rem (idxOf e.1) (tagOf e.1)) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, locT_c0] at h
    exact h
  have hle : 2 * idxOf e.1 + 4 ≤ L := by
    have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB e.1
    rw [hb1, List.length_append] at hxL
    omega
  exact ⟨1 + (2 * idxOf e.1 + 4) + (rem + 1), encStateB e.1, m1, by omega, hb1,
    RunsTo.trans (RunsTo.trans hdsp hread) hclr⟩

/-! ## The fifth sweep: every edge's letter is a declared letter -/

/-- The source state, read plainly at the fifth sweep's own labels. -/
def fSrcPlain : Field QLbl (Nat ⊕ Nat) :=
  tagF (unaryF (QLbl.sw .s5 .kn1) (QLbl.sw .s5 .pn1))
    (unaryF (QLbl.sw .s5 .kn1) (QLbl.sw .s5 .pn1)) (QLbl.sw .s5 .kt1)

theorem fSrcPlain_valid : Valid clProgram fSrcPlain :=
  Grammar.tagF_valid (unaryF (QLbl.sw .s5 .kn1) (QLbl.sw .s5 .pn1))
    (Grammar.unaryF_valid (QLbl.sw .s5 .kn1) (QLbl.sw .s5 .kn2) (QLbl.sw .s5 .pn1) rfl rfl)
    (unaryF (QLbl.sw .s5 .kn1) (QLbl.sw .s5 .pn1))
    (Grammar.unaryF_valid (QLbl.sw .s5 .kn1) (QLbl.sw .s5 .kn2) (QLbl.sw .s5 .pn1) rfl rfl)
    (QLbl.sw .s5 .kt1) (QLbl.sw .s5 .kt2) rfl rfl rfl

/-- Reading an edge's letter as the key: the source is read plainly first. -/
theorem teeELet (L : Nat) (e : EdgeTuple) (x x' o : List Bool) (sk rem i : Nat)
    (k : Nat ⊕ Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fEdge .s5).spec x = some (e, x')) (hki : (eletKeys e)[sk]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ 3 * L + 6 ∧ x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.sw .s5 .dsp) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.sw .s5 .park) inp (c.reverse ++ o)
          (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  have hsk : sk = 0 := by
    by_contra hne
    simp only [eletKeys] at hki
    rw [List.getElem?_eq_none (by simp; omega)] at hki
    simp at hki
  subst hsk
  have hkey : k = Sum.inl e.2.1 := by
    simp only [eletKeys, List.getElem?_cons_zero, Option.some.injEq] at hki
    exact hki.symm
  subst hkey
  obtain ⟨m1, m2, hs1, hb1, hs2, hb2, hs3⟩ := edge_parts .s5 hspec
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw .s5 .dsp) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s5 .kt1) x o (loc i 0 0 rem 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s5 .dsp) (QLbl.tag (.st' .s5 .es) NPos.p1) (QLbl.sw .s5 .kt1) Ctr.skip rfl
      .start x o (loc i 0 0 rem 0) rfl)
  have hsrc : RunsTo clProgram (costStateB e.1)
      (cfg .start (QLbl.sw .s5 .kt1) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s5 .pn1) m1 ((encStateB e.1).reverse ++ o) (loc i 0 0 rem 0)) :=
    fSrcPlain_valid.run e.1 x m1 o (loc i 0 0 rem 0) hs1 (fun d hd => by
      simp [fSrcPlain, tagF, unaryF, usesOr, usesNone] at hd)
  have hlet : RunsTo clProgram (2 * e.2.1 + 2)
      (cfg .start (QLbl.sw .s5 .pn1) m1 ((encStateB e.1).reverse ++ o) (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s5 .clr0) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)) (loc i 0 0 rem e.2.1)) := by
    rw [hb2]
    have h := numCtr_run (M := clProgram) (L1 := QLbl.sw .s5 .pn1) (L2 := QLbl.sw .s5 .pn2)
      (cont := QLbl.sw .s5 .clr0) (d := Ctr.key) rfl rfl e.2.1 m2
      ((encStateB e.1).reverse ++ o) (loc i 0 0 rem 0)
    have hk0 : loc i 0 0 rem 0 Ctr.key = ([] : List Unit) := rfl
    rw [hk0, show List.replicate e.2.1 () ++ ([] : List Unit)
      = List.replicate e.2.1 () from List.append_nil _, loc_key] at h
    exact h
  have hclr : RunsTo clProgram (rem + 1)
      (cfg .start (QLbl.sw .s5 .clr0) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)) (loc i 0 0 rem e.2.1))
      (cfg .start (QLbl.sw .s5 .park) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)) (loc i 0 0 0 e.2.1)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s5 .clr0) (cont := QLbl.sw .s5 .park) (d := Ctr.c0) rfl rem .start m2
      ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)) (loc i 0 0 rem e.2.1) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, loc_c0] at h
    exact h
  have hcost : costStateB e.1 = 2 * idxOf e.1 + 4 := by
    cases e.1 <;> simp only [costStateB, costTag, costNum, idxOf] <;> omega
  have hle1 : 2 * idxOf e.1 + 4 ≤ L := by
    have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB e.1
    rw [hb1, List.length_append] at hxL
    omega
  have hle2 : 2 * e.2.1 + 2 ≤ L := by
    have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB e.1
    rw [hb1, hb2, List.length_append, List.length_append, Grammar.length_encNum] at hxL
    omega
  refine ⟨1 + costStateB e.1 + (2 * e.2.1 + 2) + (rem + 1), encStateB e.1 ++ encNum e.2.1, m2,
    by omega, by rw [hb1, hb2, List.append_assoc], ?_⟩
  have hout : (encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)
      = (encStateB e.1 ++ encNum e.2.1).reverse ++ o := by
    simp only [List.reverse_append, List.append_assoc]
  rw [← hout]
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans hdsp hsrc) hlet) hclr

/-! ## The sixth sweep: every obligation is a declared **auxiliary** state

The dispatch is inside an edge, at each obligation, and the key is tagged — so the round's
verdict can test the tag, which is `Checker.edgeNoRoot` for that obligation. -/

theorem locTI_uses_eob (s : Sweep) (i sk bk n1 rem key tag : Nat) (d : Ctr)
    (hd : (fEOb s).uses d = true) : locTI i sk bk n1 rem key tag d = [] := by
  revert hd
  cases d <;>
    simp [locTI, wst, rstsI, Clause.fEOb, fStateAt, fNumAt, tagF, unaryF, usesOr, usesNone]

/-- The traversal's prefix inside an edge: the source and the letter are read plainly and the
obligations' count is loaded onto the inner counter. -/
theorem s6_edgePrefix (L : Nat) (e : EdgeTuple) (x x' o : List Bool) (sk rem i : Nat)
    (hxL : x.length ≤ L) (hspec : (fEdge .s6).spec x = some (e, x')) :
    ∃ (m3 : List Bool) (cpre : List Bool), x = cpre ++ m3 ∧ 2 * e.2.2.length + 2 ≤ L ∧
      decCountB (fEOb .s6).spec e.2.2.length m3 = some (e.2.2, x') ∧
      RunsTo clProgram (costStateB e.1 + (2 * e.2.1 + 2) + (2 * e.2.2.length + 2))
        (cfg .start (QLbl.tag (.st' .s6 .es) NPos.p1) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.lst (.ls' .s6 .etargets) LPos.loop) m3 (cpre.reverse ++ o)
          (locI i sk 0 e.2.2.length rem 0)) := by
  obtain ⟨m1, m2, hs1, hb1, hs2, hb2, hs3⟩ := edge_parts .s6 hspec
  have hsrc : RunsTo clProgram (costStateB e.1)
      (cfg .start (QLbl.tag (.st' .s6 .es) NPos.p1) x o (loc i sk 0 rem 0))
      (cfg .start (QLbl.num (.sn' .s6 .ew) NPos.p1) m1 ((encStateB e.1).reverse ++ o)
        (loc i sk 0 rem 0)) :=
    (fESource_valid .s6).run e.1 x m1 o (loc i sk 0 rem 0) hs1 (fun d hd => by
      simp [Clause.fESource, fStateAt, fNumAt, tagF, unaryF, usesOr, usesNone] at hd)
  have hletField : Valid clProgram (unaryF (QLbl.num (.sn' .s6 .ew) NPos.p1)
      (QLbl.lst (.ls' .s6 .etargets) LPos.l1)) :=
    Grammar.unaryF_valid (QLbl.num (.sn' .s6 .ew) NPos.p1) (QLbl.num (.sn' .s6 .ew) NPos.p2)
      (QLbl.lst (.ls' .s6 .etargets) LPos.l1) rfl rfl
  have hlet : RunsTo clProgram (2 * e.2.1 + 2)
      (cfg .start (QLbl.num (.sn' .s6 .ew) NPos.p1) m1 ((encStateB e.1).reverse ++ o)
        (loc i sk 0 rem 0))
      (cfg .start (QLbl.lst (.ls' .s6 .etargets) LPos.l1) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)) (loc i sk 0 rem 0)) :=
    hletField.run e.2.1 m1 m2 ((encStateB e.1).reverse ++ o) (loc i sk 0 rem 0) hs2
      (fun d hd => by simp [unaryF, usesNone] at hd)
  -- the obligations' count
  rw [show (fEObs .s6).spec = decListB (fEOb .s6).spec from rfl, decListB] at hs3
  cases hn : Stage.decNatBits m2 with
  | none => simp [hn] at hs3
  | some v =>
    simp only [hn] at hs3
    have hlen : e.2.2.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length (fEOb .s6).spec v.1 v.2 _ _ hs3
    have hb3 : m2 = encNum v.1 ++ v.2 := Grammar.specNum_sound m2 v.1 v.2 hn
    have hpref : RunsTo clProgram (2 * v.1 + 2)
        (cfg .start (QLbl.lst (.ls' .s6 .etargets) LPos.l1) m2
          ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)) (loc i sk 0 rem 0))
        (cfg .start (QLbl.lst (.ls' .s6 .etargets) LPos.loop) v.2
          ((encNum v.1).reverse ++
            ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)))
          (locI i sk 0 v.1 rem 0)) := by
      rw [hb3]
      have h := numCtr_run (M := clProgram) (L1 := QLbl.lst (.ls' .s6 .etargets) LPos.l1)
        (L2 := QLbl.lst (.ls' .s6 .etargets) LPos.l2)
        (cont := QLbl.lst (.ls' .s6 .etargets) LPos.loop) (d := Ctr.c1) rfl rfl v.1 v.2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)) (loc i sk 0 rem 0)
      have hc : loc i sk 0 rem 0 Ctr.c1 = ([] : List Unit) := rfl
      rw [hc, show List.replicate v.1 () ++ ([] : List Unit)
        = List.replicate v.1 () from List.append_nil _, loc_c1] at h
      exact h
    refine ⟨v.2, encStateB e.1 ++ (encNum e.2.1 ++ encNum v.1), ?_, ?_, ?_, ?_⟩
    · rw [hb1, hb2, hb3, List.append_assoc, List.append_assoc]
    · have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB e.1
      rw [hb1, hb2, hb3, List.length_append, List.length_append, List.length_append,
        Grammar.length_encNum, Grammar.length_encNum] at hxL
      rw [hlen]
      omega
    · rw [hlen]
      exact hs3
    · rw [hlen]
      have hchain := RunsTo.trans (RunsTo.trans hsrc hlet) hpref
      have hout : (encNum v.1).reverse ++
          ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
          = (encStateB e.1 ++ (encNum e.2.1 ++ encNum v.1)).reverse ++ o := by
        simp only [List.reverse_append, List.append_assoc]
      rw [hout] at hchain
      exact hchain

/-- **Skipping all of an edge's obligations**: the inner loop pops one skip tick per
obligation and reads each with the compiled state field. -/
theorem s6_skipObs (L i rem : Nat) :
    ∀ (os : List (Nat ⊕ Nat)) (x y o : List Bool) (sk : Nat), x.length ≤ L → rem ≤ L →
      decCountB (fEOb .s6).spec os.length x = some (os, y) →
      ∃ (j : Nat) (c : List Bool), j ≤ os.length * (2 * L + 3) + 1 ∧ x = c ++ y ∧
        RunsTo clProgram j
          (cfg .start (QLbl.lst (.ls' .s6 .etargets) LPos.loop) x o
            (locI i (sk + os.length) 0 os.length rem 0))
          (cfg .start (QLbl.lst (.ls' .s6 .edges) LPos.loop) y (c.reverse ++ o)
            (locI i sk 0 0 rem 0)) := by
  intro os
  induction os with
  | nil =>
    intro x y o sk _ _ hc
    simp only [List.length_nil] at hc
    rw [decCountB] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    refine ⟨1, [], by simp, by simp, ?_⟩
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.lst (.ls' .s6 .etargets) LPos.loop) (QLbl.sw .s6 .tdsp)
      (QLbl.lst (.ls' .s6 .edges) LPos.loop) Ctr.c1 rfl .start x o
      (locI i (sk + 0) 0 0 rem 0) rfl
    simpa using RunsTo.one h
  | cons ob os ih =>
    intro x y o sk hxL hrem hc
    have hlen : (ob :: os).length = os.length + 1 := by simp
    rw [hlen, decCountB] at hc
    cases h1 : (fEOb .s6).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fEOb .s6).spec os.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fEOb .s6).spec x = some (ob, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fEOb .s6).spec os.length w.2 = some (os, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        have hpop : RunsTo clProgram 1
            (cfg .start (QLbl.lst (.ls' .s6 .etargets) LPos.loop) x o
              (locI i (sk + (os.length + 1)) 0 (os.length + 1) rem 0))
            (cfg .start (QLbl.sw .s6 .tdsp) x o
              (locI i (sk + (os.length + 1)) 0 os.length rem 0)) := by
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
            (QLbl.lst (.ls' .s6 .etargets) LPos.loop) (QLbl.sw .s6 .tdsp)
            (QLbl.lst (.ls' .s6 .edges) LPos.loop) Ctr.c1 rfl .start x o
            (locI i (sk + (os.length + 1)) 0 (os.length + 1) rem 0)
            (List.replicate os.length ()) (by rw [locI_c1_val]; exact List.replicate_succ ..)
          rw [locI_c1] at h
          exact RunsTo.one h
        have hdsp : RunsTo clProgram 1
            (cfg .start (QLbl.sw .s6 .tdsp) x o
              (locI i (sk + (os.length + 1)) 0 os.length rem 0))
            (cfg .start (QLbl.tag (.st' .s6 .ets) NPos.p1) x o
              (locI i (sk + os.length) 0 os.length rem 0)) := by
          rw [show sk + (os.length + 1) = (sk + os.length) + 1 from by omega]
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
            (QLbl.sw .s6 .tdsp) (QLbl.tag (.st' .s6 .ets) NPos.p1) (QLbl.sw .s6 .tkt1) Ctr.skip
            rfl .start x o (locI i ((sk + os.length) + 1) 0 os.length rem 0)
            (List.replicate (sk + os.length) ())
            (by rw [locI_skip_val]; exact List.replicate_succ ..)
          rw [locI_skip] at h
          exact RunsTo.one h
        have hob := (fEOb_valid .s6).run ob x w.2 o
          (locI i (sk + os.length) 0 os.length rem 0) h1'
          (fun d hd => locTI_uses_eob .s6 i (sk + os.length) 0 os.length rem 0 0 d hd)
        have hsound : x = (fEOb .s6).enc ob ++ w.2 := (fEOb_valid .s6).sound ob x w.2 h1'
        have hcost : (fEOb .s6).cost ob ≤ 2 * ((fEOb .s6).enc ob).length :=
          (fEOb_valid .s6).cost_le ob
        have hencle : ((fEOb .s6).enc ob).length ≤ L := by
          rw [hsound, List.length_append] at hxL
          omega
        have hw2L : w.2.length ≤ L := by
          rw [hsound, List.length_append] at hxL
          omega
        obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ :=
          ih w.2 y (((fEOb .s6).enc ob).reverse ++ o) sk hw2L hrem h2'
        refine ⟨1 + 1 + (fEOb .s6).cost ob + j2, (fEOb .s6).enc ob ++ c2, ?_, ?_, ?_⟩
        · have hmul : (os.length + 1) * (2 * L + 3) = os.length * (2 * L + 3) + (2 * L + 3) :=
            Nat.succ_mul os.length (2 * L + 3)
          simp only [List.length_cons]
          omega
        · rw [hsound, hsp2, List.append_assoc]
        · have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) hob) hrun2
          rw [hlen, List.reverse_append, List.append_assoc]
          exact hchain

/-- **Locating an obligation inside an edge**, read as a tagged key. -/
theorem s6_locateOb (L i rem : Nat) :
    ∀ (os : List (Nat ⊕ Nat)) (x y o : List Bool) (sk : Nat) (k : Nat ⊕ Nat), x.length ≤ L →
      rem ≤ L → decCountB (fEOb .s6).spec os.length x = some (os, y) → os[sk]? = some k →
      ∃ (j : Nat) (c inp : List Bool), j ≤ os.length * (2 * L + 3) + (2 * L + 7) ∧
        x = c ++ inp ∧
        RunsTo clProgram j
          (cfg .start (QLbl.lst (.ls' .s6 .etargets) LPos.loop) x o
            (locI i sk 0 os.length rem 0))
          (cfg .start (QLbl.sw .s6 .park) inp (c.reverse ++ o)
            (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  intro os
  induction os with
  | nil => intro x y o sk k _ _ _ hk; simp at hk
  | cons ob os ih =>
    intro x y o sk k hxL hrem hc hk
    have hlen : (ob :: os).length = os.length + 1 := by simp
    rw [hlen, decCountB] at hc
    have hmul : (os.length + 1) * (2 * L + 3) = os.length * (2 * L + 3) + (2 * L + 3) :=
      Nat.succ_mul os.length (2 * L + 3)
    cases h1 : (fEOb .s6).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fEOb .s6).spec os.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fEOb .s6).spec x = some (ob, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fEOb .s6).spec os.length w.2 = some (os, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        have hpop : RunsTo clProgram 1
            (cfg .start (QLbl.lst (.ls' .s6 .etargets) LPos.loop) x o
              (locI i sk 0 (os.length + 1) rem 0))
            (cfg .start (QLbl.sw .s6 .tdsp) x o (locI i sk 0 os.length rem 0)) := by
          have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
            (QLbl.lst (.ls' .s6 .etargets) LPos.loop) (QLbl.sw .s6 .tdsp)
            (QLbl.lst (.ls' .s6 .edges) LPos.loop) Ctr.c1 rfl .start x o
            (locI i sk 0 (os.length + 1) rem 0) (List.replicate os.length ())
            (by rw [locI_c1_val]; exact List.replicate_succ ..)
          rw [locI_c1] at h
          exact RunsTo.one h
        cases sk with
        | zero =>
          have hki : k = ob := by
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            exact hk.symm
          subst hki
          have hdsp : RunsTo clProgram 1
              (cfg .start (QLbl.sw .s6 .tdsp) x o (locI i 0 0 os.length rem 0))
              (cfg .start (QLbl.sw .s6 .tkt1) x o (locI i 0 0 os.length rem 0)) :=
            RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil
              (M := clProgram) (QLbl.sw .s6 .tdsp) (QLbl.tag (.st' .s6 .ets) NPos.p1)
              (QLbl.sw .s6 .tkt1) Ctr.skip rfl .start x o (locI i 0 0 os.length rem 0) rfl)
          have hbits : x = encStateB k ++ w.2 := (fEOb_valid .s6).sound k x w.2 h1'
          have hread : RunsTo clProgram (2 * idxOf k + 4)
              (cfg .start (QLbl.sw .s6 .tkt1) x o (locI i 0 0 os.length rem 0))
              (cfg .start (QLbl.sw .s6 .clr1) w.2 ((encStateB k).reverse ++ o)
                (locTI i 0 0 os.length rem (idxOf k) (tagOf k))) := by
            rw [hbits]
            have h := Silmaril.Proofs.Computability.Pds.Work.stateTally_run (M := clProgram)
              (T1 := QLbl.sw .s6 .tkt1) (T2 := QLbl.sw .s6 .tkt2) (N1 := QLbl.sw .s6 .tkn1)
              (N2 := QLbl.sw .s6 .tkn2) (cont := QLbl.sw .s6 .clr1) (dTag := Ctr.keyTag)
              (dNum := Ctr.key) rfl rfl rfl rfl (by decide) k w.2 o
              (locTI i 0 0 os.length rem 0 0)
            have e1 : locTI i 0 0 os.length rem 0 0 Ctr.keyTag = ([] : List Unit) := rfl
            have e2 : locTI i 0 0 os.length rem 0 0 Ctr.key = ([] : List Unit) := rfl
            rw [e1, e2, List.append_nil, List.append_nil, locTI_keyTag, locTI_key] at h
            exact h
          have hclr1 : RunsTo clProgram (os.length + 1)
              (cfg .start (QLbl.sw .s6 .clr1) w.2 ((encStateB k).reverse ++ o)
                (locTI i 0 0 os.length rem (idxOf k) (tagOf k)))
              (cfg .start (QLbl.sw .s6 .clr0) w.2 ((encStateB k).reverse ++ o)
                (locT i 0 0 rem (idxOf k) (tagOf k))) := by
            have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
              (L := QLbl.sw .s6 .clr1) (cont := QLbl.sw .s6 .clr0) (d := Ctr.c1) rfl os.length
              .start w.2 ((encStateB k).reverse ++ o)
              (locTI i 0 0 os.length rem (idxOf k) (tagOf k)) rfl
            rw [show ([] : List Unit) = List.replicate 0 () from rfl, locTI_c1,
              locTI_locT] at h
            exact h
          have hclr0 : RunsTo clProgram (rem + 1)
              (cfg .start (QLbl.sw .s6 .clr0) w.2 ((encStateB k).reverse ++ o)
                (locT i 0 0 rem (idxOf k) (tagOf k)))
              (cfg .start (QLbl.sw .s6 .park) w.2 ((encStateB k).reverse ++ o)
                (locT i 0 0 0 (idxOf k) (tagOf k))) := by
            have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
              (L := QLbl.sw .s6 .clr0) (cont := QLbl.sw .s6 .park) (d := Ctr.c0) rfl rem .start
              w.2 ((encStateB k).reverse ++ o) (locT i 0 0 rem (idxOf k) (tagOf k)) rfl
            rw [show ([] : List Unit) = List.replicate 0 () from rfl, locT_c0] at h
            exact h
          have hle : 2 * idxOf k + 4 ≤ L := by
            have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB k
            rw [hbits, List.length_append] at hxL
            omega
          have hpos : os.length ≤ os.length * (2 * L + 3) :=
            Nat.le_mul_of_pos_right _ (by omega)
          refine ⟨1 + 1 + (2 * idxOf k + 4) + (os.length + 1) + (rem + 1), encStateB k, w.2, ?_,
            hbits, ?_⟩
          · simp only [List.length_cons]
            omega
          · exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) hread)
              hclr1) hclr0
        | succ sk' =>
          have hk' : os[sk']? = some k := by simpa using hk
          have hdsp : RunsTo clProgram 1
              (cfg .start (QLbl.sw .s6 .tdsp) x o (locI i (sk' + 1) 0 os.length rem 0))
              (cfg .start (QLbl.tag (.st' .s6 .ets) NPos.p1) x o
                (locI i sk' 0 os.length rem 0)) := by
            have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons
              (M := clProgram) (QLbl.sw .s6 .tdsp) (QLbl.tag (.st' .s6 .ets) NPos.p1)
              (QLbl.sw .s6 .tkt1) Ctr.skip rfl .start x o
              (locI i (sk' + 1) 0 os.length rem 0) (List.replicate sk' ())
              (by rw [locI_skip_val]; exact List.replicate_succ ..)
            rw [locI_skip] at h
            exact RunsTo.one h
          have hob := (fEOb_valid .s6).run ob x w.2 o (locI i sk' 0 os.length rem 0) h1'
            (fun d hd => locTI_uses_eob .s6 i sk' 0 os.length rem 0 0 d hd)
          have hsound : x = (fEOb .s6).enc ob ++ w.2 := (fEOb_valid .s6).sound ob x w.2 h1'
          have hcost : (fEOb .s6).cost ob ≤ 2 * ((fEOb .s6).enc ob).length :=
            (fEOb_valid .s6).cost_le ob
          have hencle : ((fEOb .s6).enc ob).length ≤ L := by
            rw [hsound, List.length_append] at hxL
            omega
          have hw2L : w.2.length ≤ L := by
            rw [hsound, List.length_append] at hxL
            omega
          obtain ⟨j2, c2, inp, hj2, hsp2, hrun2⟩ :=
            ih w.2 y (((fEOb .s6).enc ob).reverse ++ o) sk' k hw2L hrem h2' hk'
          refine ⟨1 + 1 + (fEOb .s6).cost ob + j2, (fEOb .s6).enc ob ++ c2, inp, ?_, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · rw [hsound, hsp2, List.append_assoc]
          · have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) hob) hrun2
            rw [List.reverse_append, List.append_assoc]
            exact hchain

/-- Skipping an edge on the sixth sweep: its obligations are read one by one, each spending a
tick of the **global** skip countdown. -/
theorem s6_skip (L : Nat) (e : EdgeTuple) (x x' o : List Bool) (sk rem i : Nat)
    (hxL : x.length ≤ L) (hrem : rem ≤ L) (hspec : (fEdge .s6).spec x = some (e, x')) :
    ∃ (j : Nat) (c : List Bool), j ≤ L * (2 * L + 3) + (4 * L + 7) ∧ x = c ++ x' ∧
      RunsTo clProgram j
        (cfg .start (QLbl.tag (.st' .s6 .es) NPos.p1) x o
          (loc i (sk + (eobKeys e).length) 0 rem 0))
        (cfg .start (QLbl.lst (.ls' .s6 .edges) LPos.loop) x' (c.reverse ++ o)
          (loc i sk 0 rem 0)) := by
  obtain ⟨m3, cpre, hb, hosle, hdc, hrun1⟩ :=
    s6_edgePrefix L e x x' o (sk + (eobKeys e).length) rem i hxL hspec
  have hkeys : (eobKeys e).length = e.2.2.length := rfl
  rw [hkeys] at hrun1
  have hm3L : m3.length ≤ L := by
    rw [hb, List.length_append] at hxL
    omega
  obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ :=
    s6_skipObs L i rem e.2.2 m3 x' (cpre.reverse ++ o) sk hm3L hrem hdc
  have hcost : costStateB e.1 = 2 * idxOf e.1 + 4 := by
    cases e.1 <;> simp only [costStateB, costTag, costNum, idxOf] <;> omega
  have hle1 : 2 * idxOf e.1 + 4 ≤ L := by
    have h := esrc_bits e
    have h3 : x = fQEdge.enc e ++ x' := fQEdge_valid.sound e x x' hspec
    rw [h3, List.length_append] at hxL
    omega
  have hle2 : 2 * e.2.1 + 2 ≤ L := by
    have h := elet_bits e
    have h3 : x = fQEdge.enc e ++ x' := fQEdge_valid.sound e x x' hspec
    rw [h3, List.length_append] at hxL
    omega
  have hpos : e.2.2.length * (2 * L + 3) ≤ L * (2 * L + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [hkeys]
  refine ⟨costStateB e.1 + (2 * e.2.1 + 2) + (2 * e.2.2.length + 2) + j2, cpre ++ c2, by omega,
    by rw [hb, hsp2, List.append_assoc], ?_⟩
  have hchain := RunsTo.trans hrun1 hrun2
  rw [List.reverse_append, List.append_assoc]
  exact hchain

/-- Reading an obligation as the **tagged** key, on the sixth sweep. -/
theorem s6_tee (L : Nat) (e : EdgeTuple) (x x' o : List Bool) (sk rem i : Nat)
    (k : Nat ⊕ Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fEdge .s6).spec x = some (e, x')) (hki : (eobKeys e)[sk]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ L * (2 * L + 3) + (6 * L + 13) ∧ x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.tag (.st' .s6 .es) NPos.p1) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.sw .s6 .park) inp (c.reverse ++ o)
          (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  obtain ⟨m3, cpre, hb, hosle, hdc, hrun1⟩ := s6_edgePrefix L e x x' o sk rem i hxL hspec
  have hm3L : m3.length ≤ L := by
    rw [hb, List.length_append] at hxL
    omega
  obtain ⟨j2, c2, inp, hj2, hsp2, hrun2⟩ :=
    s6_locateOb L i rem e.2.2 m3 x' (cpre.reverse ++ o) sk k hm3L hrem hdc hki
  have hcost : costStateB e.1 = 2 * idxOf e.1 + 4 := by
    cases e.1 <;> simp only [costStateB, costTag, costNum, idxOf] <;> omega
  have hle1 : 2 * idxOf e.1 + 4 ≤ L := by
    have h := esrc_bits e
    have h3 : x = fQEdge.enc e ++ x' := fQEdge_valid.sound e x x' hspec
    rw [h3, List.length_append] at hxL
    omega
  have hle2 : 2 * e.2.1 + 2 ≤ L := by
    have h := elet_bits e
    have h3 : x = fQEdge.enc e ++ x' := fQEdge_valid.sound e x x' hspec
    rw [h3, List.length_append] at hxL
    omega
  have hpos : e.2.2.length * (2 * L + 3) ≤ L * (2 * L + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨costStateB e.1 + (2 * e.2.1 + 2) + (2 * e.2.2.length + 2) + j2, cpre ++ c2, inp,
    by omega, by rw [hb, hsp2, List.append_assoc], ?_⟩
  have hchain := RunsTo.trans hrun1 hrun2
  rw [List.reverse_append, List.append_assoc]
  exact hchain

/-! ## The edge sweeps, as passes -/

/-- The membership-and-tag verdict, on a key the table contains with the `r` tag. -/
theorem goodTagged (site : SwSite QLbl) (bs : List Bool) (rvdT : QLbl)
    (hrvd : clProgram site.rvd = flagContStmt rvdT)
    (hrvdT : clProgram rvdT = flagContOn .keyTag site.clrF)
    (hclrF : clProgram site.clrF = clearStmt .flag site.clrF site.clrK)
    (hbs : 1 ≤ bs.length) (i : Nat) (k : Nat ⊕ Nat) (m : Nat) (hm : 0 < m)
    (ht : 0 < tagOf k) (hmle : m ≤ bs.length) :
    ∃ (j tt : Nat), j ≤ bs.length + 2 ∧ tt ≤ bs.length ∧ RunsTo clProgram j
      (cfg .start site.rvd [] bs.reverse (vflT i m (idxOf k) (tagOf k)))
      (cfg .start site.clrK [] bs.reverse (vflT i 0 (idxOf k) tt)) := by
  obtain ⟨hg, -⟩ := Table.verdict_tagged site bs rvdT hrvd hrvdT hclrF i m (idxOf k) (tagOf k)
  obtain ⟨j, tt, hj, httlt, hrun⟩ := hg ⟨hm, ht⟩
  have h2 := Silmaril.Proofs.Computability.Pds.Work.tagOf_le k
  exact ⟨j, tt, by omega, by omega, hrun⟩

/-- And on one that fails either test. -/
theorem badTagged (site : SwSite QLbl) (bs : List Bool) (rvdT : QLbl)
    (hrvd : clProgram site.rvd = flagContStmt rvdT)
    (hrvdT : clProgram rvdT = flagContOn .keyTag site.clrF)
    (hclrF : clProgram site.clrF = clearStmt .flag site.clrF site.clrK)
    (i : Nat) (k : Nat ⊕ Nat) (m : Nat) (hbad : ¬ (0 < m ∧ 0 < tagOf k)) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ bs.length + 2 ∧ RunsTo clProgram j
      (cfg .start site.rvd [] bs.reverse (vflT i m (idxOf k) (tagOf k))) c ∧
      Halted clProgram c ∧ accepts c = false := by
  obtain ⟨-, hbd⟩ := Table.verdict_tagged site bs rvdT hrvd hrvdT hclrF i m (idxOf k) (tagOf k)
  obtain ⟨j, c, hj, hrun, hhalt, hacc⟩ := hbd hbad
  exact ⟨j, c, by omega, hrun, hhalt, hacc⟩

/-- A right tag is a positive tally. -/
theorem tagOf_pos (k : Nat ⊕ Nat) : 0 < tagOf k ↔ k.isRight = true := by
  cases k <;> simp [tagOf]

/-- The edge key lists are no longer than the encoding. -/
theorem edges_len_le {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    t.2.2.2.1.length ≤ bs.length := by
  obtain ⟨j1, cA, x, y, hj1, hel, hxL, hdc, hrun1⟩ :=
    clPrefixEdges .s4 (by decide) (by decide) (by decide) rfl h rfl 0 0
  omega

theorem esrcKeys_len (es : List EdgeTuple) : (es.flatMap esrcKeys).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.length_append, ih, esrcKeys, List.length_cons,
      List.length_nil, List.length_cons]
    omega

theorem eletKeys_len (es : List EdgeTuple) : (es.flatMap eletKeys).length = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.length_append, ih, eletKeys, List.length_cons,
      List.length_nil, List.length_cons]
    omega

/-- **The fourth sweep is a pass**: every edge's source state — a tagged key — is declared. -/
theorem pass4 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s4 .states) LPos.l1)
      (QLbl.lst (.ls' .s5 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.2.1.flatMap esrcKeys).all fun k => decide (k ∈ t.1)) := by
  obtain ⟨r1, hdec⟩ := statesTable h
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hbs2 := bs_pos h
  have hks : (t.2.2.2.1.flatMap esrcKeys).length ≤ bs.length := by
    rw [esrcKeys_len]
    exact edges_len_le h
  have hkle : ∀ k ∈ t.2.2.2.1.flatMap esrcKeys, idxOf k ≤ bs.length := by
    intro k hk
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.1 hk
    have h1 := edge_bits h e he
    have h2 := esrc_bits e
    have h3 : k = e.1 := by
      simp only [esrcKeys, List.mem_singleton] at hmem
      exact hmem
    rw [h3]
    omega
  have hp := Table.sweep_pass sw4 sw4_ok (tblStates_ok .s4 (by decide)) bs []
    bs r1 t.1 0 (by rw [List.nil_append]) hdec
    (fun i ki ti => by
      rw [List.reverse_nil]
      exact RunsTo.refl clProgram _)
    hasle hitems (clLoc bs.length) (bs.length + 2) le_rfl (t.2.2.2.1.flatMap esrcKeys)
    (fun k => decide (k ∈ t.1)) hks hkle
    (fun i k hmem hok => by
      refine goodPlain sw4 bs rfl rfl i k _ ((hits_states t k).2 hok) ?_ ?_
      · have := Silmaril.Proofs.Computability.Pds.Work.countHits_le (idxOf k) (tagOf k) idxOf
          tagOf t.1
        omega
      · have := Silmaril.Proofs.Computability.Pds.Work.tagOf_le k
        omega)
    (fun i k hmem hok => by
      refine badPlain sw4 bs rfl rfl i k _ ?_
      by_contra hne
      have := (hits_states t k).1 (by omega)
      rw [hok] at this
      simp at this)
    (fun i k hki =>
      clLocate .s4 .edges t.2.2.2.1 (fEdge .s4).spec esrcKeys (QLbl.sw .s4 .dsp)
        (QLbl.sw .s4 .park) (2 * bs.length + 1) (2 * bs.length + 6) (6 * bs.length + 2)
        (by rw [clStep]; omega) (by rw [clStep]; omega) (by rw [clStep]; omega) rfl
        (clPrefixEdges .s4 (by decide) (by decide) (by decide) rfl h rfl)
        (fun e x x' o sk rem i hxL hrem hspec => by
          have h' := skipEdge .s4 (by decide) bs.length rfl e x x' o sk rem i hxL hrem hspec
          rw [show (esrcKeys e).length = 1 from rfl]
          exact h')
        (fun e x x' o sk rem i k hxL hrem hspec hki' =>
          teeESrc bs.length e x x' o sk rem i k hxL hrem hspec hki')
        i k hki)
    (clExhaust .s4 .edges t.2.2.2.1 (fEdge .s4).spec esrcKeys (QLbl.sw .s4 .dsp)
      (2 * bs.length + 1) (6 * bs.length + 2) (by rw [clStep]; omega) (by rw [clStep]; omega)
      rfl (clPrefixEdges .s4 (by decide) (by decide) (by decide) rfl h rfl)
      (fun e x x' o sk rem i hxL hrem hspec => by
        have h' := skipEdge .s4 (by decide) bs.length rfl e x x' o sk rem i hxL hrem hspec
        rw [show (esrcKeys e).length = 1 from rfl]
        exact h'))
  have hp2 : Pass clProgram bs (QLbl.lst (.ls' .s4 .states) LPos.l1)
      (QLbl.lst (.ls' .s5 .states) LPos.l1)
      (((t.2.2.2.1.flatMap esrcKeys).length + 1) *
        (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4)))
      ((t.2.2.2.1.flatMap esrcKeys).all fun k => decide (k ∈ t.1)) := hp
  refine Table.Pass.mono hp2 ?_
  have hmul : ((t.2.2.2.1.flatMap esrcKeys).length + 1) *
      (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4))
      ≤ (bs.length + 1) * (clRound bs.length + (3 * bs.length + 4)) := by
    refine Nat.mul_le_mul (by omega) ?_
    rw [clRound, swRound, swRound]
    omega
  rw [clSweep]
  omega

/-- **The fifth sweep is a pass**: every edge's letter is declared. -/
theorem pass5 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s5 .states) LPos.l1)
      (QLbl.lst (.ls' .s6 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.2.1.flatMap eletKeys).all fun k => decide (idxOf k ∈ t.2.1)) := by
  obtain ⟨mid, r2, hb, hm, hspec⟩ := lettersTable5 h
  obtain ⟨hitems, hasle⟩ := letters_le h
  have hbs2 := bs_pos h
  have hks : (t.2.2.2.1.flatMap eletKeys).length ≤ bs.length := by
    rw [eletKeys_len]
    exact edges_len_le h
  have hkle : ∀ k ∈ t.2.2.2.1.flatMap eletKeys, idxOf k ≤ bs.length := by
    intro k hk
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.1 hk
    have h1 := edge_bits h e he
    have h2 := elet_bits e
    have h3 : k = Sum.inl e.2.1 := by
      simp only [eletKeys, List.mem_singleton] at hmem
      exact hmem
    rw [h3]
    show e.2.1 ≤ bs.length
    omega
  have hcost : (fPStates .s5).cost t.1 ≤ 2 * bs.length + 2 := by
    have h1 := (fPStates_valid .s5).cost_le t.1
    have h2 : bs.length = ((fPStates .s5).enc t.1).length + mid.length := by
      rw [hb, List.length_append]
    omega
  have hp := Table.sweep_pass sw5 sw5_ok tblLetters5_ok bs ((fPStates .s5).enc t.1) mid r2
    t.2.1 ((fPStates .s5).cost t.1) hb hm
    (fun i ki ti => by
      have h' := (fPStates_valid .s5).run t.1 bs mid [] (locT i 0 0 0 ki ti) hspec
        (fun d hd => locT_uses_pstates .s5 i 0 0 ki ti d hd)
      rw [List.append_nil] at h'
      exact h')
    hasle hitems (clLoc bs.length) (bs.length + 2) le_rfl (t.2.2.2.1.flatMap eletKeys)
    (fun k => decide (idxOf k ∈ t.2.1)) hks hkle
    (fun i k hmem hok => by
      obtain ⟨e, he, hmm⟩ := List.mem_flatMap.1 hmem
      refine goodPlain sw5 bs rfl rfl i k _
        ((hits_letters t k (eletKeys_tag e k hmm)).2 hok) ?_ ?_
      · have := Silmaril.Proofs.Computability.Pds.Work.countHits_le (idxOf k) (tagOf k) id
          (fun _ => 0) t.2.1
        omega
      · rw [eletKeys_tag e k hmm]
        omega)
    (fun i k hmem hok => by
      obtain ⟨e, he, hmm⟩ := List.mem_flatMap.1 hmem
      refine badPlain sw5 bs rfl rfl i k _ ?_
      by_contra hne
      have := (hits_letters t k (eletKeys_tag e k hmm)).1 (by omega)
      rw [hok] at this
      simp at this)
    (fun i k hki =>
      clLocate .s5 .edges t.2.2.2.1 (fEdge .s5).spec eletKeys (QLbl.sw .s5 .dsp)
        (QLbl.sw .s5 .park) (2 * bs.length + 1) (3 * bs.length + 6) (6 * bs.length + 2)
        (by rw [clStep]; omega) (by rw [clStep]; omega) (by rw [clStep]; omega) rfl
        (clPrefixEdges .s5 (by decide) (by decide) (by decide) rfl h rfl)
        (fun e x x' o sk rem i hxL hrem hspec' => by
          have h' := skipEdge .s5 (by decide) bs.length rfl e x x' o sk rem i hxL hrem hspec'
          rw [show (eletKeys e).length = 1 from rfl]
          exact h')
        (fun e x x' o sk rem i k hxL hrem hspec' hki' =>
          teeELet bs.length e x x' o sk rem i k hxL hrem hspec' hki')
        i k hki)
    (clExhaust .s5 .edges t.2.2.2.1 (fEdge .s5).spec eletKeys (QLbl.sw .s5 .dsp)
      (2 * bs.length + 1) (6 * bs.length + 2) (by rw [clStep]; omega) (by rw [clStep]; omega)
      rfl (clPrefixEdges .s5 (by decide) (by decide) (by decide) rfl h rfl)
      (fun e x x' o sk rem i hxL hrem hspec' => by
        have h' := skipEdge .s5 (by decide) bs.length rfl e x x' o sk rem i hxL hrem hspec'
        rw [show (eletKeys e).length = 1 from rfl]
        exact h'))
  have hp2 : Pass clProgram bs (QLbl.lst (.ls' .s5 .states) LPos.l1)
      (QLbl.lst (.ls' .s6 .states) LPos.l1)
      (((t.2.2.2.1.flatMap eletKeys).length + 1) *
        (swRound bs.length (clLoc bs.length) ((fPStates .s5).cost t.1) + (3 * bs.length + 4)))
      ((t.2.2.2.1.flatMap eletKeys).all fun k => decide (idxOf k ∈ t.2.1)) := hp
  refine Table.Pass.mono hp2 ?_
  have hmul : ((t.2.2.2.1.flatMap eletKeys).length + 1) *
      (swRound bs.length (clLoc bs.length) ((fPStates .s5).cost t.1) + (3 * bs.length + 4))
      ≤ (bs.length + 1) * (clRound bs.length + (3 * bs.length + 4)) := by
    refine Nat.mul_le_mul (by omega) ?_
    rw [clRound, swRound, swRound]
    omega
  rw [clSweep]
  omega

/-- The obligations are no more numerous than the encoding has bits. -/
theorem eobKeys_len_le {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    (t.2.2.2.1.flatMap eobKeys).length ≤ bs.length := by
  obtain ⟨j1, cA, x, y, hj1, hbsA, hel, hxL, hdc, hrun1⟩ :=
    clPrefixEdges .s6 (by decide) (by decide) (by decide) rfl h rfl 0 0
  have hsound : x = t.2.2.2.1.flatMap (fEdge .s6).enc ++ y :=
    Silmaril.Proofs.Computability.Pds.Grammar.decCountB_sound fQEdge.spec fQEdge.enc
      (fun a bs' rest' hh => fQEdge_valid.sound a bs' rest' hh) t.2.2.2.1.length x t.2.2.2.1 y
      hdc
  have hflat : (t.2.2.2.1.flatMap eobKeys).length
      ≤ (t.2.2.2.1.flatMap (fEdge .s6).enc).length := by
    clear hsound hdc hrun1 hbsA hj1
    induction t.2.2.2.1 with
    | nil => simp
    | cons e es ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append]
      have h1 : (eobKeys e).length ≤ ((fEdge .s6).enc e).length := by
        have h2 : ((fEdge .s6).enc e).length = (fQEdge.enc e).length := rfl
        have h3 : (fQEdge.enc e).length
            = (encStateB e.1).length
              + ((encNum e.2.1).length + (encListB encStateB e.2.2).length) := by
          show (encStateB e.1 ++ (encNum e.2.1 ++ encListB encStateB e.2.2)).length = _
          simp only [List.length_append]
        have h4 : (encListB encStateB e.2.2).length
            = (encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length := by
          show (encNum e.2.2.length ++ e.2.2.flatMap encStateB).length = _
          simp only [List.length_append]
        have h5 : e.2.2.length ≤ (e.2.2.flatMap encStateB).length :=
          len_le_flat encStateB (fun x => by
            have := Silmaril.Proofs.Computability.Pds.Work.length_encStateB x
            omega) e.2.2
        have h6 : (eobKeys e).length = e.2.2.length := rfl
        rw [h6, h2, h3, h4]
        omega
      omega
  have h2 : bs.length = cA.length + x.length := by rw [hbsA, List.length_append]
  have h3 : x.length = (t.2.2.2.1.flatMap (fEdge .s6).enc).length + y.length := by
    rw [hsound, List.length_append]
  omega

/-- **The sixth sweep is a pass**: every obligation of every edge is a declared state **and**
carries the `r` tag — the second test is `Checker.edgeNoRoot` for that obligation. -/
theorem pass6 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s6 .states) LPos.l1)
      (QLbl.lst (.ls' .s7 .dstates) LPos.l1) (clSweep bs.length)
      ((t.2.2.2.1.flatMap eobKeys).all fun k => decide (k ∈ t.1) && k.isRight) := by
  obtain ⟨r1, hdec⟩ := statesTable h
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hbs2 := bs_pos h
  have hkle : ∀ k ∈ t.2.2.2.1.flatMap eobKeys, idxOf k ≤ bs.length := by
    intro k hk
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.1 hk
    have h1 := edge_bits h e he
    have h2 := eob_bits e k (by rw [eobKeys] at hmem; exact hmem)
    omega
  have hp := Table.sweep_pass sw6 sw6_ok (tblStates_ok .s6 (by decide)) bs []
    bs r1 t.1 0 (by rw [List.nil_append]) hdec
    (fun i ki ti => by
      rw [List.reverse_nil]
      exact RunsTo.refl clProgram _)
    hasle hitems (clLoc bs.length) (bs.length + 2) le_rfl (t.2.2.2.1.flatMap eobKeys)
    (fun k => decide (k ∈ t.1) && k.isRight) (eobKeys_len_le h) hkle
    (fun i k hmem hok => by
      rw [Bool.and_eq_true] at hok
      refine goodTagged sw6 bs (QLbl.sw .s6 .rvdT) rfl rfl rfl (by omega) i k _
        ((hits_states t k).2 hok.1) ((tagOf_pos k).2 hok.2) ?_
      have := Silmaril.Proofs.Computability.Pds.Work.countHits_le (idxOf k) (tagOf k) idxOf
        tagOf t.1
      omega)
    (fun i k hmem hok => by
      refine badTagged sw6 bs (QLbl.sw .s6 .rvdT) rfl rfl rfl i k _ ?_
      intro ⟨hm, ht⟩
      have h1 := (hits_states t k).1 hm
      have h2 := (tagOf_pos k).1 ht
      rw [Bool.and_eq_false_iff] at hok
      rcases hok with hx | hx
      · rw [h1] at hx; simp at hx
      · rw [h2] at hx; simp at hx)
    (fun i k hki =>
      clLocate .s6 .edges t.2.2.2.1 (fEdge .s6).spec eobKeys
        (QLbl.tag (.st' .s6 .es) NPos.p1) (QLbl.sw .s6 .park)
        (bs.length * (2 * bs.length + 3) + (4 * bs.length + 7))
        (bs.length * (2 * bs.length + 3) + (6 * bs.length + 13)) (6 * bs.length + 2)
        (by
          rw [clStep]
          have h3 : bs.length * (2 * bs.length + 3)
              = bs.length * (2 * bs.length + 2) + bs.length := by
            rw [show 2 * bs.length + 3 = (2 * bs.length + 2) + 1 from by omega,
              Nat.mul_add, Nat.mul_one]
          have h'' : (bs.length + 1) * (2 * bs.length + 2)
              = bs.length * (2 * bs.length + 2) + (2 * bs.length + 2) :=
            Nat.succ_mul bs.length (2 * bs.length + 2)
          omega)
        (by
          rw [clStep]
          have h3 : bs.length * (2 * bs.length + 3)
              = bs.length * (2 * bs.length + 2) + bs.length := by
            rw [show 2 * bs.length + 3 = (2 * bs.length + 2) + 1 from by omega,
              Nat.mul_add, Nat.mul_one]
          have h'' : (bs.length + 1) * (2 * bs.length + 2)
              = bs.length * (2 * bs.length + 2) + (2 * bs.length + 2) :=
            Nat.succ_mul bs.length (2 * bs.length + 2)
          omega)
        (by rw [clStep]; omega) rfl
        (clPrefixEdges .s6 (by decide) (by decide) (by decide) rfl h rfl)
        (fun e x x' o sk rem i hxL hrem hspec' =>
          s6_skip bs.length e x x' o sk rem i hxL hrem hspec')
        (fun e x x' o sk rem i k hxL hrem hspec' hki' =>
          s6_tee bs.length e x x' o sk rem i k hxL hrem hspec' hki')
        i k hki)
    (clExhaust .s6 .edges t.2.2.2.1 (fEdge .s6).spec eobKeys
      (QLbl.tag (.st' .s6 .es) NPos.p1)
      (bs.length * (2 * bs.length + 3) + (4 * bs.length + 7)) (6 * bs.length + 2)
      (by
        rw [clStep]
        have h3 : bs.length * (2 * bs.length + 3)
            = bs.length * (2 * bs.length + 2) + bs.length := by
          rw [show 2 * bs.length + 3 = (2 * bs.length + 2) + 1 from by omega,
            Nat.mul_add, Nat.mul_one]
        have h'' : (bs.length + 1) * (2 * bs.length + 2)
            = bs.length * (2 * bs.length + 2) + (2 * bs.length + 2) :=
          Nat.succ_mul bs.length (2 * bs.length + 2)
        omega)
      (by rw [clStep]; omega) rfl
      (clPrefixEdges .s6 (by decide) (by decide) (by decide) rfl h rfl)
      (fun e x x' o sk rem i hxL hrem hspec' =>
        s6_skip bs.length e x x' o sk rem i hxL hrem hspec'))
  have hp2 : Pass clProgram bs (QLbl.lst (.ls' .s6 .states) LPos.l1)
      (QLbl.lst (.ls' .s7 .dstates) LPos.l1)
      (((t.2.2.2.1.flatMap eobKeys).length + 1) *
        (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4)))
      ((t.2.2.2.1.flatMap eobKeys).all fun k => decide (k ∈ t.1) && k.isRight) := hp
  refine Table.Pass.mono hp2 ?_
  have hmul : ((t.2.2.2.1.flatMap eobKeys).length + 1) *
      (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4))
      ≤ (bs.length + 1) * (clRound bs.length + (3 * bs.length + 4)) := by
    refine Nat.mul_le_mul (by
      have := eobKeys_len_le h
      omega) ?_
    rw [clRound, swRound, swRound]
    omega
  rw [clSweep]
  omega

/-! ## The clause is the conjunction of the six sweeps -/

theorem all_split {α : Type} (f g k : α → Bool) :
    ∀ (as : List α), as.all (fun a => f a && g a && k a) = (as.all f && as.all g && as.all k) := by
  intro as
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.all_cons, List.all_cons, List.all_cons, List.all_cons, ih]
    cases f a <;> cases g a <;> cases k a <;> simp

theorem all_flatMap {α β : Type} (keys : α → List β) (p : β → Bool) :
    ∀ (as : List α), (as.flatMap keys).all p = as.all (fun a => (keys a).all p) := by
  intro as
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons, List.all_append, List.all_cons, ih]

/-- **The rules clause is what the first three sweeps decide.** -/
theorem tupleClause_eq (t : QueryTuple) :
    tupleClause t =
      (((t.2.2.1.flatMap srcKeys).all fun k => decide (k ∈ t.1)) &&
        ((t.2.2.1.flatMap popKeys).all fun k => decide (idxOf k ∈ t.2.1)) &&
          ((t.2.2.1.flatMap locKeys).all fun k => decide (k ∈ t.1))) := by
  rw [all_flatMap, all_flatMap, all_flatMap, tupleClause, all_split]
  simp only [srcKeys, popKeys, locKeys, List.all_map, List.all_cons, List.all_nil,
    Bool.and_true]
  rfl

/-- One rule's conditions, on the tuple and on the rule it denotes. -/
theorem ruleOk_tuple (t : QueryTuple) (r : RuleTuple) :
    Checker.ruleOk (toQuery t).states (toQuery t).letters (toRule r)
      = (decide ((Sum.inl r.1 : Nat ⊕ Nat) ∈ t.1) && decide (r.2.1 ∈ t.2.1) &&
        r.2.2.all fun tg => decide ((Sum.inl tg.1 : Nat ⊕ Nat) ∈ t.1)) := by
  rw [Checker.ruleOk]
  simp only [toRule, toQuery, List.all_map]
  rfl

/-- And the clause is `Checker.ruleOk` for every rule of the query the tuple denotes. -/
theorem tupleClause_rulesClause (t : QueryTuple) :
    tupleClause t = rulesClause (toQuery t) := by
  rw [tupleClause, rulesClause]
  show _ = (t.2.2.1.map toRule).all _
  rw [List.all_map]
  induction t.2.2.1 with
  | nil => rfl
  | cons r rs ih =>
    rw [List.all_cons, List.all_cons, ih,
      show (Checker.ruleOk (toQuery t).states (toQuery t).letters ∘ toRule) r
        = Checker.ruleOk (toQuery t).states (toQuery t).letters (toRule r) from rfl,
      ruleOk_tuple t r]

/-- **The edge clause is what the last three sweeps decide.** -/
theorem tupleEdges_eq (t : QueryTuple) :
    tupleEdges t =
      (((t.2.2.2.1.flatMap esrcKeys).all fun k => decide (k ∈ t.1)) &&
        ((t.2.2.2.1.flatMap eletKeys).all fun k => decide (idxOf k ∈ t.2.1)) &&
          ((t.2.2.2.1.flatMap eobKeys).all fun k => decide (k ∈ t.1) && k.isRight)) := by
  rw [all_flatMap, all_flatMap, all_flatMap, tupleEdges, all_split]
  simp only [esrcKeys, eletKeys, eobKeys, List.all_cons, List.all_nil, Bool.and_true]
  rfl

/-- And the edge clause is the edge clause of the query the tuple denotes. -/
theorem tupleEdges_edgeClause (t : QueryTuple) :
    tupleEdges t = edgeClause (toQuery t) := by
  rw [tupleEdges, edgeClause]
  show _ = (t.2.2.2.1.map toEdge).all _
  rw [List.all_map]
  induction t.2.2.2.1 with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons, List.all_cons, ih]
    rfl

/-! ## The decision -/

/-- The syntax pass hands the first sweep the restored encoding. -/
theorem clEnter {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    RunsTo clProgram (costQueryB t + 1 + (bs.length + 1))
      (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      (cfg .start (QLbl.lst (.ls' .s1 .states) LPos.l1) bs [] (loc 0 0 0 0 0)) := by
  have hdec := Grammar.queryReader_hook readsQuery_cl h
  have hdone : RunsTo clProgram 1 (cfg .start QLbl.done [] bs.reverse noCtr)
      (cfg .start (QLbl.sw .s1 .erst) [] bs.reverse noCtr) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Work.step_inputDone_nil (M := clProgram)
      QLbl.done (QLbl.sw .s1 .erst) rfl .start bs.reverse noCtr)
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s1 .erst) [] bs.reverse noCtr)
      (cfg .start (QLbl.lst (.ls' .s1 .states) LPos.l1) bs [] noCtr) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s1 .erst) (cont := QLbl.lst (.ls' .s1 .states) LPos.l1) rfl bs.reverse
      .start [] noCtr
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  have hrst2 : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s1 .erst) [] bs.reverse noCtr)
      (cfg .start (QLbl.lst (.ls' .s1 .states) LPos.l1) bs [] (loc 0 0 0 0 0)) := by
    rw [loc_noCtr]
    exact hrst
  exact RunsTo.trans (RunsTo.trans hdec hdone) hrst2

/-! ## Canonicality, as a specification

`Checker.edgeOk`'s third conjunct is **not** decided here. These are its consequences — which
is why a valid query is still accepted — and an exact characterization for the next pass. -/

/-- **Canonicality implies scope**: every obligation of a canonical list is a declared state.
The converse fails, so the machine's obligation check is strictly weaker than the conjunct. -/
theorem canon_subset (states T : List (Nat ⊕ Nat)) (h : T = Saturation.canon states T) :
    ∀ x ∈ T, x ∈ states := by
  intro x hx
  rw [h, Saturation.canon, List.mem_filter] at hx
  exact hx.1

/-- A canonical list is a **sublist** of the declared states: it fixes the order too. -/
theorem canon_sublist (states T : List (Nat ⊕ Nat)) (h : T = Saturation.canon states T) :
    T.Sublist states := by
  rw [h, Saturation.canon]
  exact List.filter_sublist

/-- And it is **not** duplicate-free in general: when the declared states repeat, a canonical
obligation list repeats with them. -/
theorem canon_dup :
    ∃ (states T : List (Nat ⊕ Nat)), T = Saturation.canon states T ∧ ¬ T.Nodup := by
  refine ⟨[Sum.inl 0, Sum.inl 0], [Sum.inl 0, Sum.inl 0], by decide, by decide⟩

/-- **The canonicality walk is the fixed point**: reading the declared states and the
obligation list together, with a membership test at each declared state, decides
`T = canon states T` exactly — duplicate declared states included. -/
theorem canonWalk_iff (T : List (Nat ⊕ Nat)) :
    ∀ (states rest : List (Nat ⊕ Nat)),
      canonWalk T states rest = true ↔ rest = Saturation.canon states T := by
  intro states
  induction states with
  | nil =>
    intro rest
    cases rest with
    | nil => simp [canonWalk, Saturation.canon]
    | cons r rs => simp [canonWalk, Saturation.canon]
  | cons q qs ih =>
    intro rest
    by_cases hq : q ∈ T
    · cases rest with
      | nil =>
        have hcan : Saturation.canon (q :: qs) T = q :: Saturation.canon qs T := by
          rw [Saturation.canon, Saturation.canon, List.filter_cons]
          simp [hq]
        rw [show canonWalk T (q :: qs) [] = (if q ∈ T then false
            else canonWalk T qs []) from rfl, hcan]
        simp [hq]
      | cons r rs =>
        have hcan : Saturation.canon (q :: qs) T = q :: Saturation.canon qs T := by
          rw [Saturation.canon, Saturation.canon, List.filter_cons]
          simp [hq]
        rw [show canonWalk T (q :: qs) (r :: rs)
            = (if q ∈ T then decide (r = q) && canonWalk T qs rs else canonWalk T qs (r :: rs))
            from rfl, hcan]
        simp only [hq, ite_true, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨h1, (ih rs).1 h2⟩
        · intro ⟨h1, h2⟩
          exact ⟨h1, (ih rs).2 h2⟩
    · rw [show canonWalk T (q :: qs) rest
          = (if q ∈ T then (match rest with
              | [] => false
              | r :: rs => decide (r = q) && canonWalk T qs rs) else canonWalk T qs rest)
          from rfl]
      have hcan : Saturation.canon (q :: qs) T = Saturation.canon qs T := by
        rw [Saturation.canon, Saturation.canon, List.filter_cons]
        simp [hq]
      simp only [hq, ite_false]
      rw [ih rest, hcan]

/-- **Every valid query satisfies the edge clause**: its source and letter conjuncts are
`edgeOk`'s first two, its `isRight` test is `edgeOk`'s fourth (`Checker.edgeNoRoot`), and the
obligations' scope follows from `edgeOk`'s canonicality conjunct. -/
theorem edgeClause_of_valid {q : Query} (h : Checker.valid q = true) : edgeClause q = true := by
  rw [Checker.valid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  have hedges := h.1.1.1.1.2
  rw [edgeClause, List.all_eq_true]
  intro e he
  have hok := (List.all_eq_true.1 hedges) e he
  rw [Checker.edgeOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok
  have hsrc : (decide (e.source ∈ q.states)) = true := hok.1.1.1
  have hlet : (decide (e.letter ∈ q.letters)) = true := hok.1.1.2
  have hcan : (decide (e.targets = Saturation.canon q.states e.targets)) = true := hok.1.2
  have hnr : Checker.edgeNoRoot e = true := hok.2
  rw [decide_eq_true_eq] at hcan
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨hsrc, hlet⟩, ?_⟩
  rw [List.all_eq_true]
  intro x hx
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (canon_subset q.states e.targets hcan x hx), ?_⟩
  rw [Checker.edgeNoRoot, List.all_eq_true] at hnr
  exact hnr x hx

/-- **Every valid query satisfies the clause**: it is `Checker.valid`'s rules conjunct. -/
theorem rulesClause_of_valid {q : Query} (h : Checker.valid q = true) :
    rulesClause q = true := by
  rw [Checker.valid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  exact h.1.1.2

end Silmaril.Proofs.Computability.Pds.Clause
