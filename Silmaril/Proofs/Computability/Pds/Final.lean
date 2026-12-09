module

public import Silmaril.Computability.Pds.Clause.Defs
public import Silmaril.Proofs.Computability.Pds.Dedup

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Final

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Dedup (valid_eq nodupClause_of_valid nodupClause_canon
  tupleNodup_nodupClause pass8)
open Silmaril.Proofs.Computability.Pds.Canon (edgesOk_iff tupleCanon_canonClause pass7)
open Silmaril.Proofs.Computability.Pds.Table (loc_c0 loc_c0_val loc_key loc_skip loc_skip_val
  loc_idx loc_noCtr locT_c0 locT_key locT_keyTag)
open Silmaril.Proofs.Computability.Pds.Grammar (numCtr_run)
open Turing

variable {L : Nat}

/-! ## The fields the last two sweeps read

The ninth sweep's subject is the **final states** list, which no earlier traversal reaches: its
prefix therefore reads the whole edges list as a compiled field. The tenth sweep's subject is
the **queried state**, one field further on. -/

/-- The edges list, as a compiled field: what the last two sweeps skip wholesale. -/
theorem fEdges_valid (s : Sweep) (hs : s = .s17 ∨ s = .s18) : Valid clProgram (fEdges s) := by
  refine fListAt_valid readsQuery_cl (.ls' s .edges) _
    (fEdge_valid s (by rcases hs with h | h <;> rw [h] <;> decide)) ?_ ?_ ?_
  · rcases hs with h | h <;> rw [h] <;> rfl
  · rcases hs with h | h <;> rw [h] <;> rfl
  · rcases hs with h | h <;> rw [h] <;> rfl

/-- A final state, read plainly. -/
theorem fFState_valid (s : Sweep) : Valid clProgram (fFState s) :=
  fStateAt_valid readsQuery_cl (.st' s .fs') (.sn' s .fn') rfl

/-- The queried state, read plainly. -/
theorem fQRoot_valid (s : Sweep) : Valid clProgram (fQRoot s) :=
  fStateAt_valid readsQuery_cl (.st' s .qs') (.sn' s .qn') rfl

/-- The final states list is a compiled field on the sweep that skips it wholesale — the tenth.
On the ninth its loop **dispatches**, which is how a final state becomes the item a round
checks. -/
theorem fFinal_valid (s : Sweep) (hs : s = .s18) : Valid clProgram (fFinal s) := by
  subst hs
  exact fListAt_valid readsQuery_cl (.ls' .s18 .final) _ (fFState_valid .s18) rfl rfl rfl

theorem fEdges_spec (s : Sweep) : (fEdges s).spec = fQEdges.spec := rfl

theorem fFinal_spec (s : Sweep) : (fFinal s).spec = fQFinal.spec := rfl

theorem fFState_spec (s : Sweep) : (fFState s).spec = fQState.spec := rfl

theorem fQRoot_spec (s : Sweep) : (fQRoot s).spec = fQState.spec := rfl

/-! ## The counters these traversals need clear -/

theorem locT_uses_edges (s : Sweep) (i sk bk key tag : Nat) (d : Ctr)
    (hd : (fEdges s).uses d = true) : locT i sk bk 0 key tag d = [] := by
  revert hd
  cases d <;>
    simp [locT, wst, rsts, rstsI, Clause.fEdges, Clause.fEdge, Clause.fESource, Clause.fEObs,
      Clause.fEOb, fListAt, fStateAt, fNumAt, prodF, tagF, listF, unaryF, usesOr, usesAdd,
      usesNone, lstCtr]

theorem locT_uses_final (s : Sweep) (i sk bk key tag : Nat) (d : Ctr)
    (hd : (fFinal s).uses d = true) : locT i sk bk 0 key tag d = [] := by
  revert hd
  cases d <;>
    simp [locT, wst, rsts, rstsI, Clause.fFinal, Clause.fFState, fListAt, fStateAt, fNumAt,
      tagF, listF, unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem locT_uses_fstate (s : Sweep) (i sk bk rem key tag : Nat) (d : Ctr)
    (hd : (fFState s).uses d = true) : locT i sk bk rem key tag d = [] := by
  revert hd
  cases d <;>
    simp [locT, wst, rsts, rstsI, Clause.fFState, fStateAt, fNumAt, tagF, unaryF, usesOr,
      usesNone]

theorem locT_uses_qroot (s : Sweep) (i sk bk rem key tag : Nat) (d : Ctr)
    (hd : (fQRoot s).uses d = true) : locT i sk bk rem key tag d = [] := by
  revert hd
  cases d <;>
    simp [locT, wst, rsts, rstsI, Clause.fQRoot, fStateAt, fNumAt, tagF, unaryF, usesOr,
      usesNone]

/-! ## What the six fields read

The whole encoding was read, so each of its fields was. -/

/-- What the first six fields read, from the fact that the whole query was read. -/
theorem query_parts {bs : List Bool} {t : QueryTuple} {rest : List Bool}
    (h : specQuery bs = some (t, rest)) :
    ∃ b1 b2 b3 b4 b5 b6, fQStates.spec bs = some (t.1, b1) ∧
      fQLetters.spec b1 = some (t.2.1, b2) ∧ fQRules.spec b2 = some (t.2.2.1, b3) ∧
      fQEdges.spec b3 = some (t.2.2.2.1, b4) ∧ fQFinal.spec b4 = some (t.2.2.2.2.1, b5) ∧
      fQState.spec b5 = some (t.2.2.2.2.2.1, b6) := by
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
                have ht5 : t.2.2.2.2.1 = u5.1 := by rw [← h.1]
                have ht6 : t.2.2.2.2.2.1 = u6.1 := by rw [← h.1]
                refine ⟨u1.2, u2.2, u3.2, u4.2, u5.2, u6.2, by rw [ht1], ?_, ?_, ?_, ?_, ?_⟩
                · rw [ht2]; exact h2
                · rw [ht3]; exact h3
                · rw [ht4]; exact h4
                · rw [ht5]; exact h5
                · rw [ht6]; exact h6

/-- A key's tag is empty exactly when it is a control root — the tenth sweep's second test. -/
theorem tagOf_left (k : Nat ⊕ Nat) : tagOf k = 0 ↔ k.isLeft = true := by
  cases k <;> simp [tagOf]

/-! ## The last two sweeps' traversal prefixes

The first four fields are read by compiled fields; then either the final states' count is
loaded onto the subject list's counter (the ninth sweep) or the final states are read too and
the queried state's dispatch is reached (the tenth). -/

/-- **The ninth sweep's traversal prefix**: the states, the letters, all the rules and all the
edges are read by compiled fields, and the final states' count is loaded. -/
theorem clPrefixFinal (s : Sweep) (hs : s = .s17 ∨ s = .s18) {bs : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, [])) (hL : bs.length = L) (i sk : Nat) :
    ∃ (j : Nat) (c x y : List Bool),
      j ≤ 8 * L + 2 ∧ bs = c ++ x ∧ t.2.2.2.2.1.length ≤ L ∧ x.length ≤ L ∧
      decCountB (fFState s).spec t.2.2.2.2.1.length x = some (t.2.2.2.2.1, y) ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs [] (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .final) LPos.loop) x (c.reverse ++ [])
          (loc i sk 0 t.2.2.2.2.1.length 0)) := by
  have hn1 : s ≠ .s1 := by rcases hs with h' | h' <;> rw [h'] <;> decide
  have hn2 : s ≠ .s2 := by rcases hs with h' | h' <;> rw [h'] <;> decide
  have hn3 : s ≠ .s3 := by rcases hs with h' | h' <;> rw [h'] <;> decide
  obtain ⟨b1, b2, b3, b4, b5, b6, hq1, hq2, hq3, hq4, hq5, -⟩ := query_parts h
  have hsound1 : bs = (fStates s).enc t.1 ++ b1 := (fStates_valid s).sound t.1 bs b1 hq1
  have hsound2 : b1 = (fLetters s).enc t.2.1 ++ b2 := (fLetters_valid s).sound t.2.1 b1 b2 hq2
  have hsound3 : b2 = (fRules s).enc t.2.2.1 ++ b3 :=
    (fRules_valid s hn1 hn2 hn3).sound t.2.2.1 b2 b3 hq3
  have hsound4 : b3 = (fEdges s).enc t.2.2.2.1 ++ b4 :=
    (fEdges_valid s hs).sound t.2.2.2.1 b3 b4 hq4
  have hr1 := (fStates_valid s).run t.1 bs b1 [] (loc i sk 0 0 0) hq1
    (fun d hd => locT_uses_states s i sk 0 0 0 d hd)
  have hr2 := (fLetters_valid s).run t.2.1 b1 b2 (((fStates s).enc t.1).reverse ++ [])
    (loc i sk 0 0 0) hq2 (fun d hd => locT_uses_letters s i sk 0 0 0 d hd)
  have hr3 := (fRules_valid s hn1 hn2 hn3).run t.2.2.1 b2 b3
    (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ []))
    (loc i sk 0 0 0) hq3 (fun d hd => locT_uses_rules s i sk 0 0 0 d hd)
  have hex3 : (fRules s).exit = QLbl.lst (.ls' s .edges) LPos.l1 := by
    rcases hs with h' | h' <;> rw [h'] <;> rfl
  rw [hex3] at hr3
  have hr4 := (fEdges_valid s hs).run t.2.2.2.1 b3 b4
    (((fRules s).enc t.2.2.1).reverse ++
      (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ [])))
    (loc i sk 0 0 0) hq4 (fun d hd => locT_uses_edges s i sk 0 0 0 d hd)
  have hex4 : (fEdges s).exit = QLbl.lst (.ls' s .final) LPos.l1 := by
    rcases hs with h' | h' <;> rw [h'] <;> rfl
  rw [hex4] at hr4
  rw [show fQFinal.spec = decListB fQState.spec from rfl, decListB] at hq5
  cases hn : Stage.decNatBits b4 with
  | none => simp [hn] at hq5
  | some v =>
    simp only [hn] at hq5
    have hlen : t.2.2.2.2.1.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length fQState.spec v.1 v.2 _ _ hq5
    have hb4 : b4 = encNum v.1 ++ v.2 := Grammar.specNum_sound b4 v.1 v.2 hn
    have hpref : RunsTo clProgram (2 * v.1 + 2)
        (cfg .start (QLbl.lst (.ls' s .final) LPos.l1) b4
          (((fEdges s).enc t.2.2.2.1).reverse ++
            (((fRules s).enc t.2.2.1).reverse ++
              (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ []))))
          (loc i sk 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .final) LPos.loop) v.2
          ((encNum v.1).reverse ++
            (((fEdges s).enc t.2.2.2.1).reverse ++
              (((fRules s).enc t.2.2.1).reverse ++
                (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ [])))))
          (loc i sk 0 v.1 0)) := by
      rw [hb4]
      have h' := numCtr_run (M := clProgram) (L1 := QLbl.lst (.ls' s .final) LPos.l1)
        (L2 := QLbl.lst (.ls' s .final) LPos.l2)
        (cont := QLbl.lst (.ls' s .final) LPos.loop) (d := Ctr.c0) rfl
        (by rcases hs with h' | h' <;> rw [h'] <;> rfl) v.1 v.2
        (((fEdges s).enc t.2.2.2.1).reverse ++
          (((fRules s).enc t.2.2.1).reverse ++
            (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ []))))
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
    have hl4 : b3.length = ((fEdges s).enc t.2.2.2.1).length + b4.length := by
      rw [hsound4, List.length_append]
    have hl5 : b4.length = 2 * v.1 + 2 + v.2.length := by
      rw [hb4, List.length_append, Grammar.length_encNum]
    have hc1 : (fStates s).cost t.1 ≤ 2 * ((fStates s).enc t.1).length :=
      (fStates_valid s).cost_le t.1
    have hc2 : (fLetters s).cost t.2.1 ≤ 2 * ((fLetters s).enc t.2.1).length :=
      (fLetters_valid s).cost_le t.2.1
    have hc3 : (fRules s).cost t.2.2.1 ≤ 2 * ((fRules s).enc t.2.2.1).length :=
      (fRules_valid s hn1 hn2 hn3).cost_le t.2.2.1
    have hc4 : (fEdges s).cost t.2.2.2.1 ≤ 2 * ((fEdges s).enc t.2.2.2.1).length :=
      (fEdges_valid s hs).cost_le t.2.2.2.1
    refine ⟨(fStates s).cost t.1 + (fLetters s).cost t.2.1 + (fRules s).cost t.2.2.1
        + (fEdges s).cost t.2.2.2.1 + (2 * v.1 + 2),
      (fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++ ((fRules s).enc t.2.2.1 ++
        ((fEdges s).enc t.2.2.2.1 ++ encNum v.1))), v.2, b5, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hL]
      omega
    · rw [hsound1, hsound2, hsound3, hsound4, hb4]
      simp only [List.append_assoc]
    · rw [← hL, hlen]
      omega
    · rw [← hL]
      omega
    · rw [hlen]
      exact hq5
    · rw [hlen]
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hr1 hr2) hr3) hr4)
        hpref
      have hout : (encNum v.1).reverse ++
          (((fEdges s).enc t.2.2.2.1).reverse ++
            (((fRules s).enc t.2.2.1).reverse ++
              (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ []))))
          = ((fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++ ((fRules s).enc t.2.2.1 ++
              ((fEdges s).enc t.2.2.2.1 ++ encNum v.1)))).reverse ++ [] := by
        simp only [List.reverse_append, List.append_assoc, List.append_nil]
      rw [hout] at hchain
      exact hchain

/-- **The tenth sweep's traversal prefix**: the first five fields are read by compiled fields,
and the queried state's dispatch is reached with the counters untouched. -/
theorem clPrefixRoot {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (hL : bs.length = L) (i sk : Nat) :
    ∃ (j : Nat) (c x y : List Bool),
      j ≤ 10 * L + 2 ∧ bs = c ++ x ∧ x.length ≤ L ∧
      (fQRoot .s18).spec x = some (t.2.2.2.2.2.1, y) ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' .s18 .states) LPos.l1) bs [] (loc i sk 0 0 0))
        (cfg .start (QLbl.sw .s18 .dsp) x (c.reverse ++ []) (loc i sk 0 0 0)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, hq1, hq2, hq3, hq4, hq5, hq6⟩ := query_parts h
  have hsound1 : bs = (fStates .s18).enc t.1 ++ b1 := (fStates_valid .s18).sound t.1 bs b1 hq1
  have hsound2 : b1 = (fLetters .s18).enc t.2.1 ++ b2 :=
    (fLetters_valid .s18).sound t.2.1 b1 b2 hq2
  have hsound3 : b2 = (fRules .s18).enc t.2.2.1 ++ b3 :=
    (fRules_valid .s18 (by decide) (by decide) (by decide)).sound t.2.2.1 b2 b3 hq3
  have hsound4 : b3 = (fEdges .s18).enc t.2.2.2.1 ++ b4 :=
    (fEdges_valid .s18 (by decide)).sound t.2.2.2.1 b3 b4 hq4
  have hsound5 : b4 = (fFinal .s18).enc t.2.2.2.2.1 ++ b5 :=
    (fFinal_valid .s18 rfl).sound t.2.2.2.2.1 b4 b5 hq5
  have hr1 := (fStates_valid .s18).run t.1 bs b1 [] (loc i sk 0 0 0) hq1
    (fun d hd => locT_uses_states .s18 i sk 0 0 0 d hd)
  have hr2 := (fLetters_valid .s18).run t.2.1 b1 b2 (((fStates .s18).enc t.1).reverse ++ [])
    (loc i sk 0 0 0) hq2 (fun d hd => locT_uses_letters .s18 i sk 0 0 0 d hd)
  have hr3 := (fRules_valid .s18 (by decide) (by decide) (by decide)).run t.2.2.1 b2 b3
    (((fLetters .s18).enc t.2.1).reverse ++ (((fStates .s18).enc t.1).reverse ++ []))
    (loc i sk 0 0 0) hq3 (fun d hd => locT_uses_rules .s18 i sk 0 0 0 d hd)
  rw [show (fRules .s18).exit = QLbl.lst (.ls' .s18 .edges) LPos.l1 from rfl] at hr3
  have hr4 := (fEdges_valid .s18 (by decide)).run t.2.2.2.1 b3 b4
    (((fRules .s18).enc t.2.2.1).reverse ++
      (((fLetters .s18).enc t.2.1).reverse ++ (((fStates .s18).enc t.1).reverse ++ [])))
    (loc i sk 0 0 0) hq4 (fun d hd => locT_uses_edges .s18 i sk 0 0 0 d hd)
  rw [show (fEdges .s18).exit = QLbl.lst (.ls' .s18 .final) LPos.l1 from rfl] at hr4
  have hr5 := (fFinal_valid .s18 rfl).run t.2.2.2.2.1 b4 b5
    (((fEdges .s18).enc t.2.2.2.1).reverse ++
      (((fRules .s18).enc t.2.2.1).reverse ++
        (((fLetters .s18).enc t.2.1).reverse ++ (((fStates .s18).enc t.1).reverse ++ []))))
    (loc i sk 0 0 0) hq5 (fun d hd => locT_uses_final .s18 i sk 0 0 0 d hd)
  rw [show (fFinal .s18).exit = QLbl.sw .s18 .dsp from rfl] at hr5
  have hl1 : bs.length = ((fStates .s18).enc t.1).length + b1.length := by
    rw [hsound1, List.length_append]
  have hl2 : b1.length = ((fLetters .s18).enc t.2.1).length + b2.length := by
    rw [hsound2, List.length_append]
  have hl3 : b2.length = ((fRules .s18).enc t.2.2.1).length + b3.length := by
    rw [hsound3, List.length_append]
  have hl4 : b3.length = ((fEdges .s18).enc t.2.2.2.1).length + b4.length := by
    rw [hsound4, List.length_append]
  have hl5 : b4.length = ((fFinal .s18).enc t.2.2.2.2.1).length + b5.length := by
    rw [hsound5, List.length_append]
  have hc1 : (fStates .s18).cost t.1 ≤ 2 * ((fStates .s18).enc t.1).length :=
    (fStates_valid .s18).cost_le t.1
  have hc2 : (fLetters .s18).cost t.2.1 ≤ 2 * ((fLetters .s18).enc t.2.1).length :=
    (fLetters_valid .s18).cost_le t.2.1
  have hc3 : (fRules .s18).cost t.2.2.1 ≤ 2 * ((fRules .s18).enc t.2.2.1).length :=
    (fRules_valid .s18 (by decide) (by decide) (by decide)).cost_le t.2.2.1
  have hc4 : (fEdges .s18).cost t.2.2.2.1 ≤ 2 * ((fEdges .s18).enc t.2.2.2.1).length :=
    (fEdges_valid .s18 (by decide)).cost_le t.2.2.2.1
  have hc5 : (fFinal .s18).cost t.2.2.2.2.1 ≤ 2 * ((fFinal .s18).enc t.2.2.2.2.1).length :=
    (fFinal_valid .s18 rfl).cost_le t.2.2.2.2.1
  refine ⟨(fStates .s18).cost t.1 + (fLetters .s18).cost t.2.1 + (fRules .s18).cost t.2.2.1
      + (fEdges .s18).cost t.2.2.2.1 + (fFinal .s18).cost t.2.2.2.2.1,
    (fStates .s18).enc t.1 ++ ((fLetters .s18).enc t.2.1 ++ ((fRules .s18).enc t.2.2.1 ++
      ((fEdges .s18).enc t.2.2.2.1 ++ (fFinal .s18).enc t.2.2.2.2.1))), b5, b6, ?_, ?_, ?_,
    hq6, ?_⟩
  · rw [← hL]
    omega
  · rw [hsound1, hsound2, hsound3, hsound4, hsound5]
    simp only [List.append_assoc]
  · rw [← hL]
    omega
  · have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hr1 hr2) hr3) hr4) hr5
    have hout : ((fFinal .s18).enc t.2.2.2.2.1).reverse ++
        (((fEdges .s18).enc t.2.2.2.1).reverse ++
          (((fRules .s18).enc t.2.2.1).reverse ++
            (((fLetters .s18).enc t.2.1).reverse ++ (((fStates .s18).enc t.1).reverse ++ []))))
        = ((fStates .s18).enc t.1 ++ ((fLetters .s18).enc t.2.1 ++
            ((fRules .s18).enc t.2.2.1 ++ ((fEdges .s18).enc t.2.2.2.1 ++
              (fFinal .s18).enc t.2.2.2.2.1)))).reverse ++ [] := by
      simp only [List.reverse_append, List.append_assoc, List.append_nil]
    rw [hout] at hchain
    exact hchain

/-! ## The ninth sweep: every final state is declared

Skipping a final state is the compiled state field; checking one reads it as the **tagged**
key — so a final control root and a final auxiliary state are different keys. -/

/-- Skipping a final state. -/
theorem skipFinal (s : Sweep) (hdsp0 : clProgram (QLbl.sw s .dsp)
      = loopCtr .skip (QLbl.tag (.st' s .fs') NPos.p1) (QLbl.sw s .kt1))
    (L : Nat) (a : Nat ⊕ Nat) (x x' o : List Bool) (sk rem i : Nat) (hxL : x.length ≤ L)
    (_hrem : rem ≤ L) (hspec : (fFState s).spec x = some (a, x')) :
    ∃ (j : Nat) (c : List Bool), j ≤ 2 * L + 1 ∧ x = c ++ x' ∧ RunsTo clProgram j
      (cfg .start (QLbl.sw s .dsp) x o (loc i (sk + 1) 0 rem 0))
      (cfg .start (QLbl.lst (.ls' s .final) LPos.loop) x' (c.reverse ++ o)
        (loc i sk 0 rem 0)) := by
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw s .dsp) x o (loc i (sk + 1) 0 rem 0))
      (cfg .start (QLbl.tag (.st' s .fs') NPos.p1) x o (loc i sk 0 rem 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw s .dsp) (QLbl.tag (.st' s .fs') NPos.p1) (QLbl.sw s .kt1) Ctr.skip hdsp0
      .start x o (loc i (sk + 1) 0 rem 0) (List.replicate sk ())
      (by rw [loc_skip_val]; exact List.replicate_succ ..)
    rw [loc_skip] at h
    exact RunsTo.one h
  have hread := (fFState_valid s).run a x x' o (loc i sk 0 rem 0) hspec
    (fun d hd => locT_uses_fstate s i sk 0 rem 0 0 d hd)
  have hsound : x = (fFState s).enc a ++ x' := (fFState_valid s).sound a x x' hspec
  have hcost : (fFState s).cost a ≤ 2 * ((fFState s).enc a).length :=
    (fFState_valid s).cost_le a
  have hlen : ((fFState s).enc a).length ≤ L := by
    rw [hsound, List.length_append] at hxL
    omega
  exact ⟨1 + (fFState s).cost a, (fFState s).enc a, by omega, hsound,
    RunsTo.trans hdsp hread⟩

/-- Reading a final state as the **tagged** key. -/
theorem teeFinal (L : Nat) (a : Nat ⊕ Nat) (x x' o : List Bool) (sk rem i : Nat)
    (k : Nat ⊕ Nat) (hxL : x.length ≤ L) (hrem : rem ≤ L)
    (hspec : (fFState .s17).spec x = some (a, x')) (hki : (finKeys a)[sk]? = some k) :
    ∃ (j : Nat) (c inp : List Bool), j ≤ 2 * L + 6 ∧ x = c ++ inp ∧
      RunsTo clProgram j
        (cfg .start (QLbl.sw .s17 .dsp) x o (loc i sk 0 rem 0))
        (cfg .start (QLbl.sw .s17 .park) inp (c.reverse ++ o)
          (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  have hsk : sk = 0 := by
    by_contra hne
    simp only [finKeys] at hki
    rw [List.getElem?_eq_none (by simp; omega)] at hki
    simp at hki
  subst hsk
  have hkey : k = a := by
    simp only [finKeys, List.getElem?_cons_zero, Option.some.injEq] at hki
    exact hki.symm
  subst hkey
  have hsound : x = encStateB k ++ x' := (fFState_valid .s17).sound k x x' hspec
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw .s17 .dsp) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s17 .kt1) x o (loc i 0 0 rem 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s17 .dsp) (QLbl.tag (.st' .s17 .fs') NPos.p1) (QLbl.sw .s17 .kt1) Ctr.skip rfl
      .start x o (loc i 0 0 rem 0) rfl)
  have hread : RunsTo clProgram (2 * idxOf k + 4)
      (cfg .start (QLbl.sw .s17 .kt1) x o (loc i 0 0 rem 0))
      (cfg .start (QLbl.sw .s17 .clr0) x' ((encStateB k).reverse ++ o)
        (locT i 0 0 rem (idxOf k) (tagOf k))) := by
    rw [hsound]
    have h := Silmaril.Proofs.Computability.Pds.Work.stateTally_run (M := clProgram)
      (T1 := QLbl.sw .s17 .kt1) (T2 := QLbl.sw .s17 .kt2) (N1 := QLbl.sw .s17 .kn1)
      (N2 := QLbl.sw .s17 .kn2) (cont := QLbl.sw .s17 .clr0) (dTag := Ctr.keyTag)
      (dNum := Ctr.key) rfl rfl rfl rfl (by decide) k x' o (locT i 0 0 rem 0 0)
    have e1 : locT i 0 0 rem 0 0 Ctr.keyTag = ([] : List Unit) := rfl
    have e2 : locT i 0 0 rem 0 0 Ctr.key = ([] : List Unit) := rfl
    rw [e1, e2, List.append_nil, List.append_nil, locT_keyTag, locT_key] at h
    exact h
  have hclr : RunsTo clProgram (rem + 1)
      (cfg .start (QLbl.sw .s17 .clr0) x' ((encStateB k).reverse ++ o)
        (locT i 0 0 rem (idxOf k) (tagOf k)))
      (cfg .start (QLbl.sw .s17 .park) x' ((encStateB k).reverse ++ o)
        (locT i 0 0 0 (idxOf k) (tagOf k))) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s17 .clr0) (cont := QLbl.sw .s17 .park) (d := Ctr.c0) rfl rem .start x'
      ((encStateB k).reverse ++ o) (locT i 0 0 rem (idxOf k) (tagOf k)) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, locT_c0] at h
    exact h
  have hle : 2 * idxOf k + 4 ≤ L := by
    have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB k
    rw [hsound, List.length_append] at hxL
    omega
  exact ⟨1 + (2 * idxOf k + 4) + (rem + 1), encStateB k, x', by omega, hsound,
    RunsTo.trans (RunsTo.trans hdsp hread) hclr⟩

/-- The final states are no more numerous than the encoding has bits, and each one's index is
bounded by it. -/
theorem final_le {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    (t.2.2.2.2.1.flatMap finKeys).length ≤ bs.length ∧
      ∀ k ∈ t.2.2.2.2.1.flatMap finKeys, idxOf k ≤ bs.length := by
  obtain ⟨j1, cA, x, y, hj1, hbsA, hfl, hxL, hdc, hrun1⟩ :=
    clPrefixFinal .s17 (by decide) h rfl 0 0
  have hsound : x = t.2.2.2.2.1.flatMap (fFState .s17).enc ++ y :=
    Silmaril.Proofs.Computability.Pds.Grammar.decCountB_sound (fFState .s17).spec
      (fFState .s17).enc (fun a bs' rest' hh => (fFState_valid .s17).sound a bs' rest' hh)
      t.2.2.2.2.1.length x t.2.2.2.2.1 y hdc
  have hlen : (t.2.2.2.2.1.flatMap (fFState .s17).enc).length ≤ x.length := by
    rw [hsound, List.length_append]
    omega
  have hflat : ∀ k ∈ t.2.2.2.2.1, 2 * idxOf k + 4
      ≤ (t.2.2.2.2.1.flatMap (fFState .s17).enc).length := by
    intro k hk
    have h1 := flat_len_le (fFState .s17).enc t.2.2.2.2.1 k hk
    have h2 : ((fFState .s17).enc k).length = 2 * idxOf k + 4 :=
      Silmaril.Proofs.Computability.Pds.Work.length_encStateB k
    omega
  refine ⟨?_, ?_⟩
  · rw [show t.2.2.2.2.1.flatMap finKeys = t.2.2.2.2.1 from by
      induction t.2.2.2.2.1 with
      | nil => rfl
      | cons a as ih => rw [List.flatMap_cons, ih]; rfl]
    omega
  · intro k hk
    have hmem : k ∈ t.2.2.2.2.1 := by
      obtain ⟨a, ha, hkm⟩ := List.mem_flatMap.1 hk
      simp only [finKeys, List.mem_singleton] at hkm
      rw [hkm]
      exact ha
    have h1 := hflat k hmem
    omega

theorem sw17_ok : SwOk clProgram sw17 where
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

theorem sw18_ok : SwOk clProgram sw18 where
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

/-- **The ninth sweep is a pass**: every final state is a declared state. -/
theorem pass9 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s17 .states) LPos.l1)
      (QLbl.lst (.ls' .s18 .states) LPos.l1) (clSweep bs.length)
      ((t.2.2.2.2.1.flatMap finKeys).all fun k => decide (k ∈ t.1)) := by
  obtain ⟨r1, hdec⟩ := statesTable h
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hbs2 := bs_pos h
  obtain ⟨hks, hkle⟩ := final_le h
  have hp := Table.sweep_pass sw17 sw17_ok (tblStates_ok .s17 (by decide)) bs []
    bs r1 t.1 0 (by rw [List.nil_append]) hdec
    (fun i ki ti => by
      rw [List.reverse_nil]
      exact RunsTo.refl clProgram _)
    hasle hitems (clLoc bs.length) (bs.length + 2) le_rfl (t.2.2.2.2.1.flatMap finKeys)
    (fun k => decide (k ∈ t.1)) hks hkle
    (fun i k hmem hok => by
      refine goodPlain sw17 bs rfl rfl i k _ ((hits_states t k).2 hok) ?_ ?_
      · have := Silmaril.Proofs.Computability.Pds.Work.countHits_le (idxOf k) (tagOf k) idxOf
          tagOf t.1
        omega
      · have := Silmaril.Proofs.Computability.Pds.Work.tagOf_le k
        omega)
    (fun i k hmem hok => by
      refine badPlain sw17 bs rfl rfl i k _ ?_
      by_contra hne
      have := (hits_states t k).1 (by omega)
      rw [hok] at this
      simp at this)
    (fun i k hki =>
      clLocate .s17 .final t.2.2.2.2.1 (fFState .s17).spec finKeys (QLbl.sw .s17 .dsp)
        (QLbl.sw .s17 .park) (2 * bs.length + 1) (2 * bs.length + 6) (8 * bs.length + 2)
        (by rw [clStep]; omega) (by rw [clStep]; omega) (by rw [clStep]; omega) rfl
        (clPrefixFinal .s17 (by decide) h rfl)
        (fun a x x' o sk rem i hxL hrem hspec => by
          have h' := skipFinal .s17 rfl bs.length a x x' o sk rem i hxL hrem hspec
          rw [show (finKeys a).length = 1 from rfl]
          exact h')
        (fun a x x' o sk rem i k hxL hrem hspec hki' =>
          teeFinal bs.length a x x' o sk rem i k hxL hrem hspec hki')
        i k hki)
    (clExhaust .s17 .final t.2.2.2.2.1 (fFState .s17).spec finKeys (QLbl.sw .s17 .dsp)
      (2 * bs.length + 1) (8 * bs.length + 2) (by rw [clStep]; omega) (by rw [clStep]; omega)
      rfl (clPrefixFinal .s17 (by decide) h rfl)
      (fun a x x' o sk rem i hxL hrem hspec => by
        have h' := skipFinal .s17 rfl bs.length a x x' o sk rem i hxL hrem hspec
        rw [show (finKeys a).length = 1 from rfl]
        exact h'))
  have hp2 : Pass clProgram bs (QLbl.lst (.ls' .s17 .states) LPos.l1)
      (QLbl.lst (.ls' .s18 .states) LPos.l1)
      (((t.2.2.2.2.1.flatMap finKeys).length + 1) *
        (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4)))
      ((t.2.2.2.2.1.flatMap finKeys).all fun k => decide (k ∈ t.1)) := hp
  refine Table.Pass.mono hp2 ?_
  have hmul : ((t.2.2.2.2.1.flatMap finKeys).length + 1) *
      (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4))
      ≤ (bs.length + 1) * (clRound bs.length + (3 * bs.length + 4)) := by
    refine Nat.mul_le_mul (by omega) ?_
    rw [clRound, swRound, swRound]
    omega
  rw [clSweep]
  omega

/-! ## The tenth sweep: the queried root is a declared control root

One round, one key — the queried state — and a verdict that also tests that the key's tag is
**empty**, which is `Sum.isLeft`. -/

/-- Locating the queried state: the prefix, then the dispatch reads it as the tagged key. -/
theorem rootLocate {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i : Nat) (k : Nat ⊕ Nat) (hki : [t.2.2.2.2.2.1][i]? = some k) :
    ∃ (j : Nat) (inp o : List Bool), j ≤ clLoc bs.length ∧ o.reverse ++ inp = bs ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' .s18 .states) LPos.l1) bs [] (loc i i 0 0 0))
        (cfg .start (QLbl.sw .s18 .park) inp o (locT i 0 0 0 (idxOf k) (tagOf k))) := by
  have hi : i = 0 := by
    by_contra hne
    rw [List.getElem?_eq_none (by simp; omega)] at hki
    simp at hki
  subst hi
  have hkey : k = t.2.2.2.2.2.1 := by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hki
    exact hki.symm
  subst hkey
  obtain ⟨j1, cA, x, y, hj1, hbsA, hxL, hspec, hrun1⟩ := clPrefixRoot h rfl 0 0
  rw [List.append_nil] at hrun1
  have hsound : x = encStateB t.2.2.2.2.2.1 ++ y :=
    (fQRoot_valid .s18).sound t.2.2.2.2.2.1 x y hspec
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw .s18 .dsp) x cA.reverse
      (loc 0 0 0 0 0))
      (cfg .start (QLbl.sw .s18 .kt1) x cA.reverse (loc 0 0 0 0 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s18 .dsp) (QLbl.tag (.st' .s18 .qs') NPos.p1) (QLbl.sw .s18 .kt1) Ctr.skip rfl
      .start x cA.reverse (loc 0 0 0 0 0) rfl)
  have hread : RunsTo clProgram (2 * idxOf t.2.2.2.2.2.1 + 4)
      (cfg .start (QLbl.sw .s18 .kt1) x cA.reverse (loc 0 0 0 0 0))
      (cfg .start (QLbl.sw .s18 .clr0) y
        ((encStateB t.2.2.2.2.2.1).reverse ++ cA.reverse)
        (locT 0 0 0 0 (idxOf t.2.2.2.2.2.1) (tagOf t.2.2.2.2.2.1))) := by
    rw [hsound]
    have h' := Silmaril.Proofs.Computability.Pds.Work.stateTally_run (M := clProgram)
      (T1 := QLbl.sw .s18 .kt1) (T2 := QLbl.sw .s18 .kt2) (N1 := QLbl.sw .s18 .kn1)
      (N2 := QLbl.sw .s18 .kn2) (cont := QLbl.sw .s18 .clr0) (dTag := Ctr.keyTag)
      (dNum := Ctr.key) rfl rfl rfl rfl (by decide) t.2.2.2.2.2.1 y cA.reverse
      (locT 0 0 0 0 0 0)
    have e1 : locT 0 0 0 0 0 0 Ctr.keyTag = ([] : List Unit) := rfl
    have e2 : locT 0 0 0 0 0 0 Ctr.key = ([] : List Unit) := rfl
    rw [e1, e2, List.append_nil, List.append_nil, locT_keyTag, locT_key] at h'
    exact h'
  have hclr : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s18 .clr0) y
        ((encStateB t.2.2.2.2.2.1).reverse ++ cA.reverse)
        (locT 0 0 0 0 (idxOf t.2.2.2.2.2.1) (tagOf t.2.2.2.2.2.1)))
      (cfg .start (QLbl.sw .s18 .park) y
        ((encStateB t.2.2.2.2.2.1).reverse ++ cA.reverse)
        (locT 0 0 0 0 (idxOf t.2.2.2.2.2.1) (tagOf t.2.2.2.2.2.1))) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s18 .clr0) (cont := QLbl.sw .s18 .park) (d := Ctr.c0) rfl 0 .start y
      ((encStateB t.2.2.2.2.2.1).reverse ++ cA.reverse)
      (locT 0 0 0 0 (idxOf t.2.2.2.2.2.1) (tagOf t.2.2.2.2.2.1)) rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, locT_c0] at h'
    exact h'
  have hle : 2 * idxOf t.2.2.2.2.2.1 + 4 ≤ bs.length := by
    have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB t.2.2.2.2.2.1
    rw [hsound, List.length_append] at hxL
    omega
  have hstep : 1 ≤ clStep bs.length := by rw [clStep]; omega
  have hmul : clStep bs.length ≤ (bs.length + 2) * clStep bs.length :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨j1 + 1 + (2 * idxOf t.2.2.2.2.2.1 + 4) + 1, y,
    (encStateB t.2.2.2.2.2.1).reverse ++ cA.reverse, ?_, ?_,
    RunsTo.trans (RunsTo.trans (RunsTo.trans hrun1 hdsp) hread) hclr⟩
  · have hf : 2 * bs.length + 2 ≤ (bs.length + 1) * (2 * bs.length + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h1 : 10 * bs.length + 2 ≤ clStep bs.length := by rw [clStep]; omega
    have h2 : (bs.length + 2) * clStep bs.length
        = bs.length * clStep bs.length + clStep bs.length + clStep bs.length := by
      rw [show bs.length + 2 = bs.length + 1 + 1 from rfl, Nat.add_mul, Nat.add_mul,
        Nat.one_mul]
    have h3 : 2 * bs.length + 6 ≤ clStep bs.length := by rw [clStep]; omega
    rw [clLoc]
    omega
  · rw [hbsA, hsound]
    simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]

/-- And finding none left: the queried state is read plainly, and the sweep ends. -/
theorem rootExhaust {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∃ (j : Nat) (inp o : List Bool), j ≤ clLoc bs.length ∧ o.reverse ++ inp = bs ∧
      RunsTo clProgram j
        (cfg .start (QLbl.lst (.ls' .s18 .states) LPos.l1) bs []
          (loc [t.2.2.2.2.2.1].length [t.2.2.2.2.2.1].length 0 0 0))
        (cfg .start (QLbl.sw .s18 .exh) inp o (loc [t.2.2.2.2.2.1].length 0 0 0 0)) := by
  obtain ⟨j1, cA, x, y, hj1, hbsA, hxL, hspec, hrun1⟩ := clPrefixRoot h rfl 1 1
  rw [List.append_nil] at hrun1
  have hsound : x = encStateB t.2.2.2.2.2.1 ++ y :=
    (fQRoot_valid .s18).sound t.2.2.2.2.2.1 x y hspec
  have hdsp : RunsTo clProgram 1 (cfg .start (QLbl.sw .s18 .dsp) x cA.reverse
      (loc 1 1 0 0 0))
      (cfg .start (QLbl.tag (.st' .s18 .qs') NPos.p1) x cA.reverse
        (loc 1 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s18 .dsp) (QLbl.tag (.st' .s18 .qs') NPos.p1) (QLbl.sw .s18 .kt1) Ctr.skip rfl
      .start x cA.reverse (loc 1 1 0 0 0) (List.replicate 0 ())
      (by rw [loc_skip_val]; exact List.replicate_succ ..)
    rw [loc_skip] at h'
    exact RunsTo.one h'
  have hread := (fQRoot_valid .s18).run t.2.2.2.2.2.1 x y cA.reverse (loc 1 0 0 0 0)
    hspec (fun d hd => locT_uses_qroot .s18 1 0 0 0 0 0 d hd)
  rw [show (fQRoot .s18).exit = QLbl.sw .s18 .exh from rfl,
    show (fQRoot .s18).enc t.2.2.2.2.2.1 = encStateB t.2.2.2.2.2.1 from rfl] at hread
  have hcost : (fQRoot .s18).cost t.2.2.2.2.2.1 ≤ 2 * (encStateB t.2.2.2.2.2.1).length :=
    (fQRoot_valid .s18).cost_le t.2.2.2.2.2.1
  have hlen : (encStateB t.2.2.2.2.2.1).length ≤ bs.length := by
    rw [hsound, List.length_append] at hxL
    omega
  refine ⟨j1 + 1 + (fQRoot .s18).cost t.2.2.2.2.2.1, y,
    (encStateB t.2.2.2.2.2.1).reverse ++ cA.reverse, ?_, ?_, ?_⟩
  · have hf : 2 * bs.length + 2 ≤ (bs.length + 1) * (2 * bs.length + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h1 : 10 * bs.length + 2 ≤ clStep bs.length := by rw [clStep]; omega
    have h2 : (bs.length + 2) * clStep bs.length
        = bs.length * clStep bs.length + clStep bs.length + clStep bs.length := by
      rw [show bs.length + 2 = bs.length + 1 + 1 from rfl, Nat.add_mul, Nat.add_mul,
        Nat.one_mul]
    have h3 : 2 * bs.length + 1 ≤ clStep bs.length := by rw [clStep]; omega
    rw [clLoc]
    omega
  · rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse, hbsA, hsound]
    simp only [List.append_assoc]
  · have hchain := RunsTo.trans (RunsTo.trans hrun1 hdsp) hread
    rw [show ([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)).length = 1 from rfl]
    exact hchain

/-- **The tenth sweep is a pass**: the queried state is a declared state **and** a control
root. -/
theorem pass10 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s18 .states) LPos.l1) (QLbl.sw .s18 .acc)
      (clSweep bs.length)
      (([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)).all fun k =>
        k.isLeft && decide (k ∈ t.1)) := by
  obtain ⟨r1, hdec⟩ := statesTable h
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hbs2 := bs_pos h
  have hks : ([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)).length ≤ bs.length := by
    show 1 ≤ bs.length
    omega
  have hkle : ∀ k ∈ ([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)), idxOf k ≤ bs.length := by
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    obtain ⟨j1, cA, x, y, hj1, hbsA, hxL, hspec, -⟩ := clPrefixRoot h rfl 0 0
    have hsound : x = encStateB t.2.2.2.2.2.1 ++ y :=
      (fQRoot_valid .s18).sound t.2.2.2.2.2.1 x y hspec
    have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB t.2.2.2.2.2.1
    rw [hsound, List.length_append] at hxL
    omega
  have hp := Table.sweep_pass sw18 sw18_ok (tblStates_ok .s18 (by decide)) bs []
    bs r1 t.1 0 (by rw [List.nil_append]) hdec
    (fun i ki ti => by
      rw [List.reverse_nil]
      exact RunsTo.refl clProgram _)
    hasle hitems (clLoc bs.length) (bs.length + 2) le_rfl
    ([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)) (fun k => k.isLeft && decide (k ∈ t.1)) hks hkle
    (fun i k hmem hok => by
      rw [Bool.and_eq_true] at hok
      obtain ⟨hl, hm⟩ := hok
      obtain ⟨hg, -⟩ := Table.verdict_left (M := clProgram) sw18 bs (QLbl.sw .s18 .rvdT) rfl rfl rfl i
        (countHits (idxOf k) (tagOf k) idxOf tagOf t.1) (idxOf k) (tagOf k)
      obtain ⟨j, hj, hrun⟩ := hg ⟨(hits_states t k).2 hm, (tagOf_left k).2 hl⟩
      have hcnt := Silmaril.Proofs.Computability.Pds.Work.countHits_le (idxOf k) (tagOf k)
        idxOf tagOf t.1
      exact ⟨j, 0, by omega, by omega, hrun⟩)
    (fun i k hmem hok => by
      obtain ⟨-, hbd⟩ := Table.verdict_left (M := clProgram) sw18 bs (QLbl.sw .s18 .rvdT) rfl rfl rfl i
        (countHits (idxOf k) (tagOf k) idxOf tagOf t.1) (idxOf k) (tagOf k)
      obtain ⟨j, c, hj, hrun, hhalt, hacc⟩ := hbd (by
        intro ⟨hm, ht⟩
        rw [Bool.and_eq_false_iff] at hok
        rcases hok with hx | hx
        · rw [(tagOf_left k).1 ht] at hx
          simp at hx
        · rw [(hits_states t k).1 hm] at hx
          simp at hx)
      exact ⟨j, c, by omega, hrun, hhalt, hacc⟩)
    (fun i k hki => rootLocate h i k hki) (rootExhaust h)
  have hp2 : Pass clProgram bs (QLbl.lst (.ls' .s18 .states) LPos.l1) (QLbl.sw .s18 .acc)
      ((([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)).length + 1) *
        (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4)))
      (([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)).all fun k => k.isLeft && decide (k ∈ t.1)) := hp
  refine Table.Pass.mono hp2 ?_
  have hmul : (([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)).length + 1) *
      (swRound bs.length (clLoc bs.length) 0 + (3 * bs.length + 4))
      ≤ (bs.length + 1) * (clRound bs.length + (3 * bs.length + 4)) := by
    refine Nat.mul_le_mul (by show 1 + 1 ≤ bs.length + 1; omega) ?_
    rw [clRound, swRound, swRound]
    omega
  rw [clSweep]
  omega

/-! ## The two clauses the two sweeps decide -/

/-- **The final-states clause is what the ninth sweep decides.** -/
theorem tupleFinal_eq (t : QueryTuple) :
    tupleFinal t = (t.2.2.2.2.1.flatMap finKeys).all fun k => decide (k ∈ t.1) := by
  rw [all_flatMap, tupleFinal]
  simp only [finKeys, List.all_cons, List.all_nil, Bool.and_true]

/-- **And the root clause is what the tenth decides.** -/
theorem tupleRoot_eq (t : QueryTuple) :
    tupleRoot t
      = (([t.2.2.2.2.2.1] : List (Nat ⊕ Nat)).all fun k => k.isLeft && decide (k ∈ t.1)) := by
  rw [tupleRoot]
  simp only [List.all_cons, List.all_nil, Bool.and_true]

/-- The final-states clause on the tuple is the clause of the query it denotes. -/
theorem tupleFinal_finalClause (t : QueryTuple) : tupleFinal t = finalClause (toQuery t) := rfl

/-- And so is the root clause. -/
theorem tupleRoot_rootClause (t : QueryTuple) : tupleRoot t = rootClause (toQuery t) := rfl


/-! ## The decision, on every bit string

Ten passes, composed with `Table.Pass.seq`: the conjunction they decide is `Checker.valid`,
exactly. -/

/-- **The ten passes, composed**: from the first sweep's entry, with the encoding on the input
stack and every counter clear, the machine either reaches the tenth sweep's exit with **exactly
that configuration** — the encoding intact, every counter clear — or halts rejecting. This is
the interface a solver pass is wired to: `Table.Pass.seq` takes it and a solver's own `Pass` to
the conjunction, and the acceptance clause at `.sw .s18 .acc` is the one clause that would be
replaced by the solver's entry. -/
theorem clPassAll {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s1 .states) LPos.l1) (QLbl.sw .s18 .acc)
      (8 * clSweep bs.length + cnSweep bs.length + ddSweep bs.length) (clLang bs) := by
  have hs12 := Table.Pass.seq (pass1 h) (pass2 h)
  have hs123 := Table.Pass.seq hs12 (pass3 h)
  have hs1234 := Table.Pass.seq hs123 (pass4 h)
  have hs12345 := Table.Pass.seq hs1234 (pass5 h)
  have hs6 := Table.Pass.seq hs12345 (pass6 h)
  have hs7 := Table.Pass.seq hs6 (pass7 h)
  have hs8 := Table.Pass.seq hs7 (pass8 h)
  have hs9 := Table.Pass.seq hs8 (pass9 h)
  have hall := Table.Pass.seq hs9 (pass10 h)
  simp only [clLang, h, tupleClause_eq, tupleEdges_eq, tupleFinal_eq, tupleRoot_eq,
    Bool.and_assoc]
  simp only [Bool.and_assoc] at hall
  exact Table.Pass.mono hall (by omega)

/-- **The machine decides the clause on every bit string.** It halts within `clBound |bits|`
transitions and accepts **iff** the bits are a complete query encoding whose query is
`Checker.valid` (`clLang_valid`). On acceptance the **encoding is intact** on the input stack
with every counter clear. -/
theorem clReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
          = some c ∧
        Halted clProgram c ∧ (accepts c = true ↔ clLang bs = true) ∧
        (accepts c = true → c = hlt .accept bs [] noCtr) := by
  have hrb : 10 * bs.length + 20 ≤ clBound bs.length := by
    rw [clBound]
    omega
  cases hq : specQuery bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
      (Grammar.fQuery_valid_of readsQuery_cl).rej bs [] noCtr hq (fun _ _ => rfl)
    refine ⟨j, hlt .reject bs' o' cs', by omega, hrun,
      Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_,
      fun hx => absurd hx (by
        rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp)⟩
    rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt, clLang, hq]
    simp
  | some u =>
    obtain ⟨t, rest⟩ := u
    cases rest with
    | cons b rest =>
      have hrun1 := (Grammar.fQuery_valid_of readsQuery_cl).run t bs (b :: rest) [] noCtr hq
        (fun _ _ => rfl)
      have hcost : costQueryB t ≤ 2 * bs.length := by
        have h1 := (Grammar.fQuery_valid_of readsQuery_cl).cost_le t
        have h2 := (Grammar.fQuery_valid_of readsQuery_cl).sound t bs (b :: rest) hq
        rw [show fQuery.enc = encQueryB from rfl] at h1 h2
        rw [show fQuery.cost = costQueryB from rfl] at h1
        have h3 : bs.length = (encQueryB t).length + (b :: rest).length := by
          rw [h2, List.length_append]
        omega
      refine ⟨costQueryB t + 1, hlt .reject rest ((encQueryB t).reverse ++ []) noCtr,
        by omega, RunsTo.trans hrun1 (RunsTo.one
          (Silmaril.Proofs.Computability.Pds.Work.step_inputDone_cons (M := clProgram)
            QLbl.done (QLbl.sw .s1 .erst) rfl .start b rest
            ((fQuery.enc t).reverse ++ []) noCtr)),
        Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_,
        fun hx => absurd hx (by
          rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]; simp)⟩
      rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt, clLang, hq]
      simp
    | nil =>
      have hcost : costQueryB t ≤ 2 * bs.length := by
        have h1 := (Grammar.fQuery_valid_of readsQuery_cl).cost_le t
        have h2 := (Grammar.fQuery_valid_of readsQuery_cl).sound t bs [] hq
        rw [show fQuery.enc = encQueryB from rfl] at h1 h2
        rw [show fQuery.cost = costQueryB from rfl] at h1
        have h3 : bs.length = (encQueryB t).length := by
          rw [h2, List.length_append]
          simp
        omega
      obtain ⟨j2, c, hj2, hrun2, hhalt, hiff, hfmt⟩ := Table.Pass.decides (clPassAll hq) rfl
      refine ⟨costQueryB t + 1 + (bs.length + 1) + j2, c, ?_,
        RunsTo.trans (clEnter hq) hrun2, hhalt, hiff, ?_⟩
      · rw [clBound]
        omega
      · intro hx
        rw [hfmt hx, ← loc_noCtr]

/-- **The accepted input is the encoding, ready to run on**: when the conjunction holds the
machine halts accepting with the bits it was given back on the input stack and every counter
clear — the configuration a solver pass would be handed. -/
theorem clReady {bs : List Bool} (h : clLang bs = true) :
    ∃ (j : Nat), j ≤ clBound bs.length ∧
      runSteps clProgram j (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        = some (hlt .accept bs [] noCtr) := by
  obtain ⟨j, c, hj, hrun, -, hiff, hfmt⟩ := clReader_decides bs
  exact ⟨j, hj, by rw [hrun, hfmt (hiff.2 h)]⟩

/-! ## The clause, at the source level -/

/-- **The machine's language, in source terms**: all six conjuncts. -/
theorem clLang_iff (bs : List Bool) :
    clLang bs = true ↔
      ∃ t : QueryTuple, specQuery bs = some (t, []) ∧
        rulesClause (toQuery t) = true ∧ edgeClause (toQuery t) = true ∧
          canonClause (toQuery t) = true ∧ nodupClause (toQuery t) = true ∧
            finalClause (toQuery t) = true ∧ rootClause (toQuery t) = true := by
  constructor
  · intro hb
    cases hq : specQuery bs with
    | none => simp only [clLang, hq] at hb; simp at hb
    | some u =>
      obtain ⟨t, rest⟩ := u
      cases rest with
      | cons b r => simp only [clLang, hq] at hb; simp at hb
      | nil =>
        simp only [clLang, hq] at hb
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          Bool.and_eq_true] at hb
        exact ⟨t, rfl, by rw [← tupleClause_rulesClause]; exact hb.1.1.1.1.1,
          by rw [← tupleEdges_edgeClause]; exact hb.1.1.1.1.2,
          by rw [← tupleCanon_canonClause]; exact hb.1.1.1.2,
          by rw [← tupleNodup_nodupClause]; exact hb.1.1.2,
          by rw [← tupleFinal_finalClause]; exact hb.1.2,
          by rw [← tupleRoot_rootClause]; exact hb.2⟩
  · intro ⟨t, hq, hsc, hed, hcn, hnd, hfn, hrt⟩
    simp only [clLang, hq]
    rw [tupleClause_rulesClause, tupleEdges_edgeClause, tupleCanon_canonClause,
      tupleNodup_nodupClause, tupleFinal_finalClause, tupleRoot_rootClause, hsc, hed, hcn, hnd,
      hfn, hrt]
    rfl

/-- **On coded token strings it is a condition on the decoded query.** -/
theorem clLang_tokensBits (ts : List Tok) :
    clLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ rulesClause q = true ∧
        edgeClause q = true ∧ canonClause q = true ∧ nodupClause q = true ∧
          finalClause q = true ∧ rootClause q = true := by
  constructor
  · intro hb
    obtain ⟨t, hq, hsc, hed, hcn, hnd, hfn, hrt⟩ := (clLang_iff _).1 hb
    exact ⟨toQuery t, (Grammar.specQuery_decQuery ts (toQuery t)).1 ⟨t, hq, rfl⟩, hsc, hed, hcn,
      hnd, hfn, hrt⟩
  · intro ⟨q, hq, hsc, hed, hcn, hnd, hfn, hrt⟩
    obtain ⟨t, ht, htq⟩ := (Grammar.specQuery_decQuery ts q).2 hq
    exact (clLang_iff _).2 ⟨t, ht, by rw [htq]; exact hsc, by rw [htq]; exact hed,
      by rw [htq]; exact hcn, by rw [htq]; exact hnd, by rw [htq]; exact hfn,
      by rw [htq]; exact hrt⟩

/-! ## What the machine decides, in the checker's own terms -/

/-- **`Checker.valid` is those six clauses.** The edges' conjunct splits into the membership
clause and canonicality (`edgesOk_iff`), and on canonical obligation lists the pairwise test
**is** `q.edges.Nodup` (`nodupClause_canon`). -/
theorem valid_iff_clauses (q : Query) :
    Checker.valid q = true ↔ rulesClause q = true ∧ edgeClause q = true ∧
      canonClause q = true ∧ nodupClause q = true ∧ finalClause q = true ∧
      rootClause q = true := by
  rw [valid_eq, validEdgesRules]
  constructor
  · intro hv
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at hv
    obtain ⟨⟨⟨⟨⟨hnd, hedges⟩, hrules⟩, hfinal⟩, hleft⟩, hmem⟩ := hv
    have hsplit : edgeClause q = true ∧ canonClause q = true := by
      rw [← edgesOk_iff] at hedges
      rw [Bool.and_eq_true] at hedges
      exact hedges
    refine ⟨hrules, hsplit.1, hsplit.2, ?_, hfinal, ?_⟩
    · rw [nodupClause_canon hsplit.2]
      exact hnd
    · rw [rootClause, Bool.and_eq_true]
      exact ⟨hleft, hmem⟩
  · intro ⟨hrules, hed, hcn, hnd, hfn, hrt⟩
    rw [rootClause, Bool.and_eq_true] at hrt
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, hrules⟩, hfn⟩, hrt.1⟩, ?_⟩
    · rw [← nodupClause_canon hcn]
      exact hnd
    · rw [← edgesOk_iff, hed, hcn]
      rfl
    · exact hrt.2

/-- **The machine's language is `Checker.valid`, exactly.** -/
theorem clLang_valid (bs : List Bool) :
    clLang bs = true ↔
      ∃ t : QueryTuple, specQuery bs = some (t, []) ∧ Checker.valid (toQuery t) = true := by
  rw [clLang_iff]
  constructor
  · intro ⟨t, hq, hsc, hed, hcn, hnd, hfn, hrt⟩
    exact ⟨t, hq, (valid_iff_clauses _).2 ⟨hsc, hed, hcn, hnd, hfn, hrt⟩⟩
  · intro ⟨t, hq, hv⟩
    obtain ⟨hsc, hed, hcn, hnd, hfn, hrt⟩ := (valid_iff_clauses _).1 hv
    exact ⟨t, hq, hsc, hed, hcn, hnd, hfn, hrt⟩

/-- **On coded token strings**: the string decodes, and the query it decodes to is valid. This
is the validator's statement — the complete-input language is `Checker.valid` on the decoded
query and nothing else, malformed and trailing input rejected. -/
theorem clLang_tokensBits_valid (ts : List Tok) :
    clLang (tokensBits ts) = true ↔
      ∃ q : Query, Encode.decQuery ts = some q ∧ Checker.valid q = true := by
  constructor
  · intro hb
    obtain ⟨t, hq, hv⟩ := (clLang_valid _).1 hb
    exact ⟨toQuery t, (Grammar.specQuery_decQuery ts (toQuery t)).1 ⟨t, hq, rfl⟩, hv⟩
  · intro ⟨q, hq, hv⟩
    obtain ⟨t, ht, htq⟩ := (Grammar.specQuery_decQuery ts q).2 hq
    exact (clLang_valid _).2 ⟨t, ht, by rw [htq]; exact hv⟩

/-- **The validator, on coded token strings**: the machine halts within the bound and accepts
exactly the encodings of valid queries, with the encoding intact at acceptance. -/
theorem clReader_valid (ts : List Tok) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound (tokensBits ts).length ∧
      runSteps clProgram j
          (cfg .start (QLbl.lst ListSite.states LPos.l1) (tokensBits ts) [] noCtr) = some c ∧
        Halted clProgram c ∧
        (accepts c = true ↔ ∃ q : Query, Encode.decQuery ts = some q ∧ Checker.valid q = true) ∧
        (accepts c = true → c = hlt .accept (tokensBits ts) [] noCtr) := by
  obtain ⟨j, c, hj, hrun, hhalt, hiff, hfmt⟩ := clReader_decides (tokensBits ts)
  exact ⟨j, c, hj, hrun, hhalt, by rw [hiff, clLang_tokensBits_valid], hfmt⟩

/-- **Every valid query's encoding is accepted.** -/
theorem clLang_of_valid {ts : List Tok} {q : Query} (hq : Encode.decQuery ts = some q)
    (h : Checker.valid q = true) : clLang (tokensBits ts) = true :=
  (clLang_tokensBits_valid ts).2 ⟨q, hq, h⟩

end Silmaril.Proofs.Computability.Pds.Final
