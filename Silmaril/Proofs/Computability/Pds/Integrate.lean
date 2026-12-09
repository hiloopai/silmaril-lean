module

public import Silmaril.Computability.Pds.Integrate.Defs
public import Silmaril.Proofs.Computability.Pds.Work

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Integrate

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Integrate
open Silmaril.Proofs.Computability.Pds.Work
open Turing

/-! ## The decoder's fields are valid for the integrated machine

Only the queried state's two labels and the finish were changed, so every other field's
validity is the compiler's own combinator re-applied here — each hypothesis `rfl`. -/

theorem iNum_valid (i : NumSite)
    (h1 : intProgram (QLbl.num i .p1) = pairFirst (QLbl.num i .p2))
    (h2 : intProgram (QLbl.num i .p2) = numSecond (QLbl.num i .p1) (numCont i)) :
    Valid intProgram (fNumAt i) :=
  Grammar.unaryF_valid (QLbl.num i .p1) (QLbl.num i .p2) (numCont i) h1 h2

theorem iState_valid (tg : TagSite) (i : NumSite) (hv : Valid intProgram (fNumAt i))
    (h1 : intProgram (QLbl.tag tg .p1) = pairFirst (QLbl.tag tg .p2))
    (h2 : intProgram (QLbl.tag tg .p2)
      = tagSecond (fNumAt i).entry (fNumAt i).entry) :
    Valid intProgram (fStateAt tg i) :=
  Grammar.tagF_valid (fNumAt i) hv (fNumAt i) hv (QLbl.tag tg .p1) (QLbl.tag tg .p2) rfl h1 h2

theorem iList_valid {α : Type} (i : ListSite) (E : Field QLbl α)
    (hV : Valid intProgram E)
    (h1 : intProgram (QLbl.lst i .l1) = pairFirst (QLbl.lst i .l2))
    (h2 : intProgram (QLbl.lst i .l2) = numSecondCtr (lstCtr i) (QLbl.lst i .l1)
      (QLbl.lst i .loop))
    (hp : intProgram (QLbl.lst i .loop) = loopCtr (lstCtr i) E.entry (lstCont i))
    (hE : E.exit = QLbl.lst i .loop) (hd : E.uses (lstCtr i) = false) :
    Valid intProgram (fListAt i E) :=
  Grammar.listF_valid E hV (lstCtr i) (QLbl.lst i .l1) (QLbl.lst i .l2) (QLbl.lst i .loop)
    (lstCont i) h1 h2 hp hE hd

theorem iStates_valid : Valid intProgram fQStates :=
  iList_valid .states _ (iState_valid .st .sn (iNum_valid .sn rfl rfl) rfl rfl) rfl rfl rfl
    rfl (by decide)

theorem iLetters_valid : Valid intProgram fQLetters :=
  iList_valid .letters _ (iNum_valid .le rfl rfl) rfl rfl rfl rfl (by decide)

theorem iRules_valid : Valid intProgram fQRules := by
  have hpu : Valid intProgram (fNumAt .pu) := iNum_valid .pu rfl rfl
  have hpush : Valid intProgram (fListAt .push (fNumAt .pu)) :=
    iList_valid .push _ hpu rfl rfl rfl rfl (by decide)
  have htarget : Valid intProgram fQTarget :=
    Grammar.prodF_valid (fNumAt .lc) (iNum_valid .lc rfl rfl) _ hpush rfl
  have htargets : Valid intProgram fQTargets :=
    iList_valid .targets _ htarget rfl rfl rfl rfl (by decide)
  have hrule : Valid intProgram fQRule :=
    Grammar.prodF_valid (fNumAt .rs) (iNum_valid .rs rfl rfl) _
      (Grammar.prodF_valid (fNumAt .rp) (iNum_valid .rp rfl rfl) _ htargets rfl) rfl
  exact iList_valid .rules _ hrule rfl rfl rfl rfl (by decide)

theorem iEdges_valid : Valid intProgram fQEdges := by
  have hetn : Valid intProgram (fNumAt .etn) := iNum_valid .etn rfl rfl
  have hets : Valid intProgram (fStateAt .ets .etn) :=
    iState_valid .ets .etn hetn rfl rfl
  have hetargets : Valid intProgram fQEdgeTargets :=
    iList_valid .etargets _ hets rfl rfl rfl rfl (by decide)
  have hedge : Valid intProgram fQEdge :=
    Grammar.prodF_valid (fStateAt .es .en) (iState_valid .es .en (iNum_valid .en rfl rfl)
      rfl rfl) _ (Grammar.prodF_valid (fNumAt .ew) (iNum_valid .ew rfl rfl) _ hetargets rfl)
      rfl
  exact iList_valid .edges _ hedge rfl rfl rfl rfl (by decide)

theorem iFinal_valid : Valid intProgram fQFinal :=
  iList_valid .final _ (iState_valid .fs .fn (iNum_valid .fn rfl rfl) rfl rfl) rfl rfl rfl
    rfl (by decide)

theorem iStack_valid : Valid intProgram fQStack :=
  iList_valid .stack _ (iNum_valid .ku rfl rfl) rfl rfl rfl rfl (by decide)

/-! ## The scan site -/

theorem intSite_ok : ScanOk intProgram intSite where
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

/-- The stack field uses only the top-level counter. -/
theorem fQStack_uses (d : Ctr) (hd : fQStack.uses d = true) : d = Ctr.c0 := by
  revert hd
  cases d <;> decide

/-! ## Pass one: the decoder, teed at the queried state -/

/-- The queried state's field, read with the tallying statements: its tag lands on `keyTag`
and its index on `key`, and control continues to the stack field. -/
theorem iQState_run (x : Nat ⊕ Nat) (bs o : List Bool) :
    RunsTo intProgram (2 * idxOf x + 4)
      (cfg .start (QLbl.tag TagSite.qs NPos.p1) (encStateB x ++ bs) o noCtr)
      (cfg .start (QLbl.lst ListSite.stack LPos.l1) bs ((encStateB x).reverse ++ o)
        (wkey noCtr x 0 0)) := by
  rw [wkey_eq]
  have h := Silmaril.Proofs.Computability.Pds.Work.stateTally_run (M := intProgram)
    (T1 := QLbl.tag TagSite.qs NPos.p1)
    (T2 := QLbl.tag TagSite.qs NPos.p2) (N1 := QLbl.num NumSite.qn NPos.p1)
    (N2 := QLbl.num NumSite.qn NPos.p2) (cont := numCont .qn) (dTag := Ctr.keyTag)
    (dNum := Ctr.key) rfl rfl rfl rfl (by decide) x bs o (wst noCtr 0 0 0 0 0 0 0 0 0 0)
  have e1 : wst noCtr 0 0 0 0 0 0 0 0 0 0 Ctr.keyTag = [] := rfl
  have e2 : wst noCtr 0 0 0 0 0 0 0 0 0 0 Ctr.key = [] := rfl
  rw [e1, e2, List.append_nil, List.append_nil, wst_keyTag, wst_key, ← noCtr_eq] at h
  exact h

/-- **Pass one.** On a parse — complete or not — the seven fields are read, the queried
state's tag and index are tallied onto the key stacks, the echoed output is the consumed bits
reversed, and control reaches the finish label with the suffix unread. -/
theorem pass1_run {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) :
    ∃ (j : Nat) (pre : List Bool), j ≤ 2 * pre.length ∧ bs = pre ++ rest ∧
      2 * idxOf (toQuery t).queryState + 4 ≤ pre.length ∧
      RunsTo intProgram j
        (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (cfg .start QLbl.done rest pre.reverse
          (wkey noCtr (toQuery t).queryState 0 0)) := by
  rw [← Grammar.fQuery_spec] at h
  -- unfold the seven-fold product
  rw [show fQuery.spec = prodSpec fQStates.spec (prodSpec fQLetters.spec
      (prodSpec fQRules.spec (prodSpec fQEdges.spec (prodSpec fQFinal.spec
        (prodSpec fQState.spec fQStack.spec))))) from rfl, prodSpec] at h
  cases h1 : fQStates.spec bs with
  | none => simp [h1] at h
  | some u1 =>
    simp only [h1, prodSpec] at h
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
                obtain ⟨ht, hrest⟩ := h
                -- the five plain fields, the teed state, and the stack field
                have r1 := iStates_valid.run u1.1 bs u1.2 [] noCtr h1 (fun _ _ => rfl)
                have r2 := iLetters_valid.run u2.1 u1.2 u2.2
                  ((fQStates.enc u1.1).reverse ++ []) noCtr h2 (fun _ _ => rfl)
                have r3 := iRules_valid.run u3.1 u2.2 u3.2
                  ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])) noCtr h3 (fun _ _ => rfl)
                have r4 := iEdges_valid.run u4.1 u3.2 u4.2
                  ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ []))) noCtr h4 (fun _ _ => rfl)
                have r5 := iFinal_valid.run u5.1 u4.2 u5.2
                  ((fQEdges.enc u4.1).reverse ++ ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])))) noCtr h5 (fun _ _ => rfl)
                have hs6 : u5.2 = encStateB u6.1 ++ u6.2 :=
                  Silmaril.Proofs.Computability.Pds.Work.specState_sound u6.1 u5.2 u6.2 h6
                have r6 := iQState_run u6.1 u6.2
                  ((fQFinal.enc u5.1).reverse ++ ((fQEdges.enc u4.1).reverse ++ ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])))))
                rw [← hs6] at r6
                have r7 := iStack_valid.run u7.1 u6.2 u7.2
                  ((encStateB u6.1).reverse ++ ((fQFinal.enc u5.1).reverse ++ ((fQEdges.enc u4.1).reverse ++ ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])))))) (wkey noCtr u6.1 0 0) h7
                  (fun d hd => by
                    rw [fQStack_uses d hd, wkey_eq]
                    rfl)
                have hq : (toQuery t).queryState = u6.1 := by
                  rw [← ht]
                  rfl
                have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
                  (RunsTo.trans (RunsTo.trans r1 r2) r3) r4) r5) r6) r7
                rw [hrest] at hchain
                refine ⟨fQStates.cost u1.1 + fQLetters.cost u2.1 + fQRules.cost u3.1 +
                  fQEdges.cost u4.1 + fQFinal.cost u5.1 + (2 * idxOf u6.1 + 4) +
                  fQStack.cost u7.1, fQStates.enc u1.1 ++ (fQLetters.enc u2.1 ++ (fQRules.enc u3.1 ++
                  (fQEdges.enc u4.1 ++ (fQFinal.enc u5.1 ++ (encStateB u6.1 ++
                    fQStack.enc u7.1))))), ?_, ?_, ?_, ?_⟩
                · have c1 := iStates_valid.cost_le u1.1
                  have c2 := iLetters_valid.cost_le u2.1
                  have c3 := iRules_valid.cost_le u3.1
                  have c4 := iEdges_valid.cost_le u4.1
                  have c5 := iFinal_valid.cost_le u5.1
                  have c7 := iStack_valid.cost_le u7.1
                  have c6 : 2 * idxOf u6.1 + 4 = (encStateB u6.1).length :=
                    (Silmaril.Proofs.Computability.Pds.Work.length_encStateB u6.1).symm
                  simp only [List.length_append]
                  omega
                · rw [iStates_valid.sound u1.1 bs u1.2 h1,
                    iLetters_valid.sound u2.1 u1.2 u2.2 h2,
                    iRules_valid.sound u3.1 u2.2 u3.2 h3,
                    iEdges_valid.sound u4.1 u3.2 u4.2 h4,
                    iFinal_valid.sound u5.1 u4.2 u5.2 h5, hs6,
                    iStack_valid.sound u7.1 u6.2 u7.2 h7, hrest]
                  simp only [List.append_assoc]
                · have hq0 : (toQuery t).queryState = u6.1 := by
                    rw [← ht]
                    rfl
                  have c6 : 2 * idxOf u6.1 + 4 = (encStateB u6.1).length :=
                    (Silmaril.Proofs.Computability.Pds.Work.length_encStateB u6.1).symm
                  rw [hq0]
                  simp only [List.length_append]
                  omega
                · have hout : (fQStates.enc u1.1 ++ (fQLetters.enc u2.1 ++ (fQRules.enc u3.1 ++
                  (fQEdges.enc u4.1 ++ (fQFinal.enc u5.1 ++ (encStateB u6.1 ++
                    fQStack.enc u7.1)))))).reverse = ((fQStack.enc u7.1).reverse ++ ((encStateB u6.1).reverse ++ ((fQFinal.enc u5.1).reverse ++ ((fQEdges.enc u4.1).reverse ++ ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ []))))))) := by
                    simp only [List.reverse_append, List.append_assoc, List.append_nil]
                  rw [hq, hout]
                  exact hchain

/-! ## Pass one's failures

If the query does not parse, some field fails; the fields before it have run, so the bound is
linear in the input. -/

theorem pass1_fail {bs : List Bool} (h : specQuery bs = none) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit), j ≤ 16 * bs.length + 8 ∧
      RunsTo intProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (hlt .reject bs' o' cs') := by
  rw [← Grammar.fQuery_spec] at h
  rw [show fQuery.spec = prodSpec fQStates.spec (prodSpec fQLetters.spec
      (prodSpec fQRules.spec (prodSpec fQEdges.spec (prodSpec fQFinal.spec
        (prodSpec fQState.spec fQStack.spec))))) from rfl] at h
  simp only [prodSpec] at h
  cases h1 : fQStates.spec bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := iStates_valid.rej bs [] noCtr h1 (fun _ _ => rfl)
    exact ⟨j, bs', o', cs', by omega, hrun⟩
  | some u1 =>
    simp only [h1] at h
    have e1 := iStates_valid.sound u1.1 bs u1.2 h1
    obtain ⟨le1, lr1⟩ : (fQStates.enc u1.1).length ≤ bs.length ∧
        u1.2.length ≤ bs.length := by
      rw [e1]
      simp only [List.length_append]
      omega
    have c1 := iStates_valid.cost_le u1.1
    have r1 := iStates_valid.run u1.1 bs u1.2 [] noCtr h1 (fun _ _ => rfl)
    cases h2 : fQLetters.spec u1.2 with
    | none =>
      obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
        iLetters_valid.rej u1.2 ((fQStates.enc u1.1).reverse ++ []) noCtr h2 (fun _ _ => rfl)
      exact ⟨_, bs', o', cs', by omega, RunsTo.trans r1 hrun⟩
    | some u2 =>
      simp only [h2] at h
      have e2 := iLetters_valid.sound u2.1 u1.2 u2.2 h2
      obtain ⟨le2, lr2⟩ : (fQLetters.enc u2.1).length ≤ bs.length ∧
          u2.2.length ≤ bs.length := by
        have h' : bs = fQStates.enc u1.1 ++ (fQLetters.enc u2.1 ++ u2.2) := by rw [e1, e2]
        rw [h']
        simp only [List.length_append]
        omega
      have c2 := iLetters_valid.cost_le u2.1
      have r2 := iLetters_valid.run u2.1 u1.2 u2.2 ((fQStates.enc u1.1).reverse ++ []) noCtr
        h2 (fun _ _ => rfl)
      cases h3 : fQRules.spec u2.2 with
      | none =>
        obtain ⟨j, bs', o', cs', hj, hrun⟩ := iRules_valid.rej u2.2
          ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])) noCtr h3 (fun _ _ => rfl)
        refine ⟨_, bs', o', cs', ?_, RunsTo.trans (RunsTo.trans r1 r2) hrun⟩
        omega
      | some u3 =>
        simp only [h3] at h
        have e3 := iRules_valid.sound u3.1 u2.2 u3.2 h3
        have c3 := iRules_valid.cost_le u3.1
        obtain ⟨le3, lr3⟩ : (fQRules.enc u3.1).length ≤ bs.length ∧ u3.2.length ≤ bs.length := by
          have h' : bs = fQStates.enc u1.1 ++ (fQLetters.enc u2.1 ++
              (fQRules.enc u3.1 ++ u3.2)) := by rw [e1, e2, e3]
          rw [h']
          simp only [List.length_append]
          omega
        have r3 := iRules_valid.run u3.1 u2.2 u3.2
          ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])) noCtr h3 (fun _ _ => rfl)
        cases h4 : fQEdges.spec u3.2 with
        | none =>
          obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
            iEdges_valid.rej u3.2
            ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ []))) noCtr h4 (fun _ _ => rfl)
          refine ⟨_, bs', o', cs', ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans r1 r2) r3)
            hrun⟩
          omega
        | some u4 =>
          simp only [h4] at h
          have e4 := iEdges_valid.sound u4.1 u3.2 u4.2 h4
          have c4 := iEdges_valid.cost_le u4.1
          obtain ⟨le4, lr4⟩ : (fQEdges.enc u4.1).length ≤ bs.length ∧ u4.2.length ≤ bs.length := by
            have h' : bs = fQStates.enc u1.1 ++ (fQLetters.enc u2.1 ++
                (fQRules.enc u3.1 ++ (fQEdges.enc u4.1 ++ u4.2))) := by rw [e1, e2, e3, e4]
            rw [h']
            simp only [List.length_append]
            omega
          have r4 := iEdges_valid.run u4.1 u3.2 u4.2
            ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ []))) noCtr h4 (fun _ _ => rfl)
          cases h5 : fQFinal.spec u4.2 with
          | none =>
            obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
              iFinal_valid.rej u4.2
              ((fQEdges.enc u4.1).reverse ++ ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])))) noCtr h5 (fun _ _ => rfl)
            refine ⟨_, bs', o', cs', ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans
              (RunsTo.trans r1 r2) r3) r4) hrun⟩
            omega
          | some u5 =>
            simp only [h5] at h
            have e5 := iFinal_valid.sound u5.1 u4.2 u5.2 h5
            have c5 := iFinal_valid.cost_le u5.1
            obtain ⟨le5, lr5⟩ : (fQFinal.enc u5.1).length ≤ bs.length ∧ u5.2.length ≤ bs.length := by
              have h' : bs = fQStates.enc u1.1 ++ (fQLetters.enc u2.1 ++
                  (fQRules.enc u3.1 ++ (fQEdges.enc u4.1 ++ (fQFinal.enc u5.1 ++ u5.2)))) := by
                rw [e1, e2, e3, e4, e5]
              rw [h']
              simp only [List.length_append]
              omega
            have r5 := iFinal_valid.run u5.1 u4.2 u5.2
              ((fQEdges.enc u4.1).reverse ++ ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])))) noCtr h5 (fun _ _ => rfl)
            cases h6 : fQState.spec u5.2 with
            | none =>
              obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
                Silmaril.Proofs.Computability.Pds.Work.stateTally_fail (M := intProgram)
                  (T1 := QLbl.tag TagSite.qs NPos.p1) (T2 := QLbl.tag TagSite.qs NPos.p2)
                  (N1 := QLbl.num NumSite.qn NPos.p1) (N2 := QLbl.num NumSite.qn NPos.p2)
                  (cont := numCont .qn) (dTag := Ctr.keyTag) (dNum := Ctr.key) rfl rfl rfl rfl
                  u5.2 h6
                  ((fQFinal.enc u5.1).reverse ++ ((fQEdges.enc u4.1).reverse ++ ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ []))))) noCtr
              refine ⟨_, bs', o', cs', ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans
                (RunsTo.trans (RunsTo.trans r1 r2) r3) r4) r5) hrun⟩
              omega
            | some u6 =>
              simp only [h6] at h
              have hs6 : u5.2 = encStateB u6.1 ++ u6.2 :=
                Silmaril.Proofs.Computability.Pds.Work.specState_sound u6.1 u5.2 u6.2 h6
              obtain ⟨le6, lr6⟩ : (encStateB u6.1).length ≤ bs.length ∧ u6.2.length ≤ bs.length := by
                have h' : bs = fQStates.enc u1.1 ++ (fQLetters.enc u2.1 ++
                    (fQRules.enc u3.1 ++ (fQEdges.enc u4.1 ++ (fQFinal.enc u5.1 ++
                      (encStateB u6.1 ++ u6.2))))) := by
                  rw [e1, e2, e3, e4, e5, hs6]
                rw [h']
                simp only [List.length_append]
                omega
              have c6 : 2 * idxOf u6.1 + 4 = (encStateB u6.1).length :=
                (Silmaril.Proofs.Computability.Pds.Work.length_encStateB u6.1).symm
              have r6 := iQState_run u6.1 u6.2
                ((fQFinal.enc u5.1).reverse ++ ((fQEdges.enc u4.1).reverse ++ ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])))))
              rw [← hs6] at r6
              cases h7 : fQStack.spec u6.2 with
              | none =>
                obtain ⟨j, bs', o', cs', hj, hrun⟩ := iStack_valid.rej u6.2
                  ((encStateB u6.1).reverse ++ ((fQFinal.enc u5.1).reverse ++ ((fQEdges.enc u4.1).reverse ++ ((fQRules.enc u3.1).reverse ++ ((fQLetters.enc u2.1).reverse ++ ((fQStates.enc u1.1).reverse ++ [])))))) (wkey noCtr u6.1 0 0) h7 (fun d hd => by rw [fQStack_uses d hd, wkey_eq]; rfl)
                refine ⟨_, bs', o', cs', ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans
                  (RunsTo.trans (RunsTo.trans (RunsTo.trans r1 r2) r3) r4) r5) r6) hrun⟩
                omega
              | some u7 => simp [h7] at h

/-! ## Pass two, and the decision -/

/-- The verdict: the flag decides. -/
theorem verdict_run_int (k : Nat ⊕ Nat) (f : Nat) (o : List Bool) :
    ∃ (c : TM2.Cfg alph QLbl St), RunsTo intProgram 1
        (cfg .start (QLbl.val VPos.verdict) [] o (wkey noCtr k f 0)) c ∧ Halted intProgram c ∧
      (accepts c = true ↔ 0 < f) := by
  match f with
  | 0 =>
    refine ⟨hlt .reject [] o (wkey noCtr k 0 0), ?_,
      Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_⟩
    · exact RunsTo.one (Silmaril.Proofs.Computability.Pds.Work.step_flag_nil
        (M := intProgram) (QLbl.val VPos.verdict) rfl .start [] o (wkey noCtr k 0 0) rfl)
    · rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]
      simp
  | m + 1 =>
    refine ⟨hlt .accept [] o (Function.update (wkey noCtr k (m + 1) 0) Ctr.flag
      (List.replicate m ())), ?_,
      Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_⟩
    · exact RunsTo.one (Silmaril.Proofs.Computability.Pds.Work.step_flag_cons
        (M := intProgram) (QLbl.val VPos.verdict) rfl .start [] o (wkey noCtr k (m + 1) 0)
        (List.replicate m ()) (by rw [wkey_eq]; exact List.replicate_succ))
    · rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]
      simp

/-- The declared-states field, as the second traversal sees it. -/
theorem states_decomp {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) :
    ∃ r1 : List Bool, bs = encNum ((toQuery t).states).length ++
      (elemsBitsOf ((toQuery t).states) ++ r1) := by
  rw [← Grammar.fQuery_spec] at h
  rw [show fQuery.spec = prodSpec fQStates.spec (prodSpec fQLetters.spec
      (prodSpec fQRules.spec (prodSpec fQEdges.spec (prodSpec fQFinal.spec
        (prodSpec fQState.spec fQStack.spec))))) from rfl] at h
  simp only [prodSpec] at h
  cases h1 : fQStates.spec bs with
  | none => simp [h1] at h
  | some u1 =>
    simp only [h1] at h
    refine ⟨u1.2, ?_⟩
    have hst : (toQuery t).states = u1.1 := by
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
                  rw [← h.1]
                  rfl
    rw [hst, iStates_valid.sound u1.1 bs u1.2 h1]
    rw [show fQStates.enc u1.1 = encListB encStateB u1.1 from rfl,
      Silmaril.Proofs.Computability.Pds.Work.encListB_eq, List.append_assoc]

/-- **The two traversals.** On a complete query encoding the machine decodes, checks that the
input is exhausted, restores it, scans the declared states against the queried one, and
arrives at the verdict with the **whole encoding reversed on the output stack**, the input
empty, the key intact and the flag holding the number of matches. -/
theorem pass2_run {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∃ (j : Nat), j + 1 ≤ intBound bs.length ∧
      RunsTo intProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        (cfg .start (QLbl.val VPos.verdict) [] bs.reverse
          (wkey noCtr (toQuery t).queryState
            (0 + countMatches (toQuery t).queryState ((toQuery t).states)) 0)) := by
  obtain ⟨j1, pre, hj1, hpre, hidx1, hrun1⟩ := pass1_run (t := t) (rest := []) h
  have hprelen : pre.length ≤ bs.length := by
    rw [hpre, List.length_append]
    omega
  have hbs : pre = bs := by rw [hpre, List.append_nil]
  rw [hbs] at hrun1 hj1 hidx1
  obtain ⟨r1, hdec⟩ := states_decomp (t := t) (rest := []) h
  have hfin : RunsTo intProgram 1
      (cfg .start QLbl.done [] bs.reverse (wkey noCtr (toQuery t).queryState 0 0))
      (cfg .start (QLbl.val VPos.rst) [] bs.reverse
        (wkey noCtr (toQuery t).queryState 0 0)) :=
    RunsTo.one (step_inputDone_nil (M := intProgram) QLbl.done (QLbl.val VPos.rst) rfl
      .start bs.reverse (wkey noCtr (toQuery t).queryState 0 0))
  have hrst : RunsTo intProgram (bs.reverse.length + 1)
      (cfg .start (QLbl.val VPos.rst) [] bs.reverse (wkey noCtr (toQuery t).queryState 0 0))
      (cfg .start (QLbl.val VPos.sl1) bs [] (wkey noCtr (toQuery t).queryState 0 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := intProgram)
      (L := QLbl.val VPos.rst) (cont := QLbl.val VPos.sl1) rfl bs.reverse .start []
      (wkey noCtr (toQuery t).queryState 0 0)
    rw [List.reverse_reverse, List.append_nil] at h
    exact h
  have hpref : RunsTo intProgram (2 * ((toQuery t).states).length + 2)
      (cfg .start (QLbl.val VPos.sl1) bs [] (wkey noCtr (toQuery t).queryState 0 0))
      (cfg .start (QLbl.val VPos.sloop) (elemsBitsOf ((toQuery t).states) ++ r1)
        ((encNum ((toQuery t).states).length).reverse ++ [])
        (wkey noCtr (toQuery t).queryState 0 ((toQuery t).states).length)) := by
    rw [hdec, wkey_eq, wkey_eq]
    have h := Silmaril.Proofs.Computability.Pds.Grammar.numCtr_run (M := intProgram)
      (L1 := QLbl.val VPos.sl1) (L2 := QLbl.val VPos.sl2) (cont := QLbl.val VPos.sloop)
      (d := Ctr.c0) rfl rfl ((toQuery t).states).length
      (elemsBitsOf ((toQuery t).states) ++ r1) []
      (wst noCtr (idxOf (toQuery t).queryState) (tagOf (toQuery t).queryState) 0 0 0 0 0 0 0 0)
    have hc : (wst noCtr (idxOf (toQuery t).queryState) (tagOf (toQuery t).queryState)
        0 0 0 0 0 0 0 0) Ctr.c0 = ([] : List Unit) := rfl
    rw [hc, show List.replicate ((toQuery t).states).length () ++ ([] : List Unit)
      = List.replicate ((toQuery t).states).length () from List.append_nil _,
      wst_c0] at h
    exact h
  obtain ⟨j3, hj3, hscan⟩ := scan_run_at intSite intSite_ok (toQuery t).queryState
    ((toQuery t).states) r1 ((encNum ((toQuery t).states).length).reverse ++ []) 0
  have hclr : RunsTo intProgram (r1.length + 1)
      (cfg .start (QLbl.val VPos.fin) r1
        ((elemsBitsOf ((toQuery t).states)).reverse ++
          ((encNum ((toQuery t).states).length).reverse ++ []))
        (wkey noCtr (toQuery t).queryState
          (0 + countMatches (toQuery t).queryState ((toQuery t).states)) 0))
      (cfg .start (QLbl.val VPos.verdict) [] bs.reverse
        (wkey noCtr (toQuery t).queryState
          (0 + countMatches (toQuery t).queryState ((toQuery t).states)) 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := intProgram)
      (L := QLbl.val VPos.fin) (cont := QLbl.val VPos.verdict) rfl r1 .start
      ((elemsBitsOf ((toQuery t).states)).reverse ++
        ((encNum ((toQuery t).states).length).reverse ++ []))
      (wkey noCtr (toQuery t).queryState
        (0 + countMatches (toQuery t).queryState ((toQuery t).states)) 0)
    have hout : r1.reverse ++ ((elemsBitsOf ((toQuery t).states)).reverse ++
        ((encNum ((toQuery t).states).length).reverse ++ [])) = bs.reverse := by
      rw [hdec]
      simp only [List.reverse_append, List.append_assoc, List.append_nil]
    rw [hout] at h
    exact h
  -- lengths, for the bound
  have hlen1 : (elemsBitsOf ((toQuery t).states)).length ≤ bs.length := by
    rw [hdec]
    simp only [List.length_append]
    omega
  have hssl : ((toQuery t).states).length ≤ bs.length := by
    have := Silmaril.Proofs.Computability.Pds.Work.length_le_elemsBits
      ((toQuery t).states)
    omega
  have hr1 : r1.length ≤ bs.length := by
    rw [hdec]
    simp only [List.length_append]
    omega
  have hidxk : idxOf (toQuery t).queryState ≤ bs.length := by omega
  have hmemidx : ∀ x ∈ (toQuery t).states, idxOf x ≤ bs.length := by
    intro x hx
    have h1 := Silmaril.Proofs.Computability.Pds.Work.idx_le_elemsBits
      ((toQuery t).states) x hx
    omega
  have hsb := Silmaril.Proofs.Computability.Pds.Work.scanBound_le
    (idxOf (toQuery t).queryState) bs.length hidxk ((toQuery t).states) hmemidx
  refine ⟨j1 + 1 + (bs.reverse.length + 1) + (2 * ((toQuery t).states).length + 2) + j3 +
    (r1.length + 1), ?_, ?_⟩
  · have hmul : (((toQuery t).states).length + 1) * (10 * bs.length + 44)
        ≤ (bs.length + 4) * (10 * bs.length + 44) :=
      Nat.mul_le_mul_right _ (by omega)
    have hd2 : (bs.length + 4) * (10 * bs.length + 60)
        = (bs.length + 4) * (10 * bs.length + 44) + (bs.length + 4) * 16 := by
      rw [← Nat.mul_add,
        show 10 * bs.length + 44 + 16 = 10 * bs.length + 60 from by omega]
    have hd3 : (bs.length + 4) * 16 = 16 * bs.length + 64 := by
      rw [Nat.mul_comm]
      omega
    rw [intBound, List.length_reverse]
    omega
  · exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      (RunsTo.trans hrun1 hfin) hrst) hpref) hscan) hclr

/-- **The integrated machine decides the root scope of a complete query.** On every bit string
it halts within `intBound |bits|` transitions — quadratic in the input length — and accepts
**iff** the bits are a complete query encoding whose queried state is one of the declared
states. -/
theorem intReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ intBound bs.length ∧
      runSteps intProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        = some c ∧
      Halted intProgram c ∧ (accepts c = true ↔ intLang bs = true) := by
  have hsmall : (bs.length + 4) * 16 ≤ intBound bs.length := by
    rw [intBound]
    exact Nat.mul_le_mul_left _ (by omega)
  cases hq : specQuery bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := pass1_fail hq
    refine ⟨j, hlt .reject bs' o' cs', ?_, hrun,
      Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_⟩
    · have h16 : (bs.length + 4) * 16 = 16 * bs.length + 64 := by
        rw [Nat.mul_comm]
        omega
      omega
    · rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt, intLang, hq]
      simp
  | some p =>
    obtain ⟨t, rest⟩ := p
    obtain ⟨j1, pre, hj1, hpre, hidx1, hrun1⟩ :=
      pass1_run (t := t) (rest := rest) (by rw [hq])
    have hprelen : pre.length ≤ bs.length := by
      rw [hpre, List.length_append]
      omega
    cases rest with
    | cons b rest' =>
      -- the input is not exhausted: the finish rejects, as `decQuery` requires
      have hstep := step_inputDone_cons (M := intProgram) QLbl.done (QLbl.val VPos.rst) rfl
        .start b rest' pre.reverse (wkey noCtr (toQuery t).queryState 0 0)
      refine ⟨j1 + 1, hlt .reject rest' pre.reverse (wkey noCtr (toQuery t).queryState 0 0), ?_,
        RunsTo.trans hrun1 (RunsTo.one hstep),
        Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_⟩
      · have h16 : (bs.length + 4) * 16 = 16 * bs.length + 64 := by
          rw [Nat.mul_comm]
          omega
        omega
      · rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt, intLang, hq]
        simp
    | nil =>
      -- the input is exhausted: the two traversals, then the verdict
      obtain ⟨j, hj, hchain⟩ := pass2_run (t := t) (by rw [hq])
      obtain ⟨c, hvr, hvh, hviff⟩ := verdict_run_int (toQuery t).queryState
        (0 + countMatches (toQuery t).queryState ((toQuery t).states)) bs.reverse
      refine ⟨j + 1, c, by omega, RunsTo.trans hchain hvr, hvh, ?_⟩
      rw [hviff, intLang, hq]
      simp only [Nat.zero_add, decide_eq_true_iff]
      exact Silmaril.Proofs.Computability.Pds.Work.countMatches_pos_iff
        (toQuery t).queryState ((toQuery t).states)

/-- **The format a further validator pass receives.** On an accepted input the machine halts
with the input stack empty, the **whole encoding reversed on the output stack** — so one more
restore replays it — the queried state still tallied on the key stacks, and every other work
stack empty but the flag. -/
theorem intReader_format {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (hin : (toQuery t).queryState ∈ (toQuery t).states) :
    ∃ (j : Nat) (cs : Ctr → List Unit), j ≤ intBound bs.length ∧
      runSteps intProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        = some (hlt .accept [] bs.reverse cs) ∧
      cs Ctr.key = List.replicate (idxOf (toQuery t).queryState) () ∧
      cs Ctr.keyTag = List.replicate (tagOf (toQuery t).queryState) () ∧
      ∀ d, d ≠ Ctr.key → d ≠ Ctr.keyTag → d ≠ Ctr.flag → cs d = [] := by
  obtain ⟨j, hj, hchain⟩ := pass2_run h
  have hpos : 0 < countMatches (toQuery t).queryState ((toQuery t).states) :=
    (Silmaril.Proofs.Computability.Pds.Work.countMatches_pos_iff _ _).2 hin
  obtain ⟨m, hm⟩ : ∃ m, 0 + countMatches (toQuery t).queryState ((toQuery t).states)
      = m + 1 := ⟨countMatches (toQuery t).queryState ((toQuery t).states) - 1, by omega⟩
  rw [hm] at hchain
  have hstep := Silmaril.Proofs.Computability.Pds.Work.step_flag_cons (M := intProgram)
    (QLbl.val VPos.verdict) rfl .start [] bs.reverse
    (wkey noCtr (toQuery t).queryState (m + 1) 0) (List.replicate m ())
    (by rw [wkey_eq]; exact List.replicate_succ)
  refine ⟨j + 1, Function.update (wkey noCtr (toQuery t).queryState (m + 1) 0) Ctr.flag
    (List.replicate m ()), by omega, RunsTo.trans hchain (RunsTo.one hstep), ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by decide), wkey_eq]
    rfl
  · rw [Function.update_of_ne (by decide), wkey_eq]
    rfl
  · intro d h1 h2 h3
    rw [Function.update_of_ne h3]
    cases d <;>
      first
        | rfl
        | exact absurd rfl h1
        | exact absurd rfl h2
        | exact absurd rfl h3

end Silmaril.Proofs.Computability.Pds.Integrate
