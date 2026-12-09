module

public import Silmaril.Proofs.Computability.Pds.Store.Cands

/-!
# The counted rule list, driven on the machine

A system is a counted list of rules. This module runs every one of them against the **same frozen
edge store**, on the same `FinTM2`: one turn a rule, the candidate records each rule's serializer
writes prepended to an accumulator the frame carries, and the list's own unary count saying when
to stop.

Three things make the turn work without Lean's help. The rule's **own** target count says where
the rule's bytes end — no separator is inserted between rules, and the boundary is found by the
machine that ran the rule. The driver's own **mark** stands between the rules still to run and the
accumulator, so the accumulator is reachable without knowing how long the rules are. And the
identity accumulator each rule's fold starts from is **written on the machine**, one clear bit per
declaration record, as those records go back on the frame.

What the run halts with is the system's candidate store: exactly `Saturation.satCandidates`'
edges, member for member.
-/

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## The steps the driver's own turn takes -/

theorem step_dv3 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .dv3 w s)
      = some (wcfg .dv4 { w with sym := (s .cand).head? }
          (Function.update s .cand (s .cand).tail)) := by
  show some (TM2.stepAux (wProgram .dv3) w s) = _
  simp only [wProgram, TM2.stepAux]
  rfl

theorem step_dv4_u (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.u :: xs) :
    TM2.step wProgram (wcfg .dv4 w s)
      = some (wcfg .dv5 { w with sym := some (WSym.tok Tok.u) }
          (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .dv4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The list is spent**: the count's terminator goes back, so the record store keeps its shape,
and the driver finishes without reading a rule. -/
theorem step_dv4_s (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg .dv4 w s)
      = some (wcfg .df0 { w with sym := some (WSym.tok Tok.s) } s) := by
  show some (TM2.stepAux (wProgram .dv4) w s) = _
  have hb : ((some (WSym.tok Tok.s) == some (WSym.tok Tok.u)) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, Option.getD_some, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

theorem step_dv13 (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg .dv13 w s)
      = some (wcfg .dv14 w (Function.update (Function.update s .cand (WSym.ssep :: s .cand))
          .str (WSym.sep :: s .str))) := by
  show some (TM2.stepAux (wProgram .dv13) w s) = _
  simp only [wProgram, TM2.stepAux,
    Function.update_of_ne (by decide : WStk.str ≠ WStk.cand)]
  rfl

theorem step_dv14_nil (w : WSt) (s : WStk → List WSym) (h : s .sbk = []) :
    TM2.step wProgram (wcfg .dv14 w s) = some (wcfg .lp0 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .dv14) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- A record's separator: that declaration's own clear bit of the identity accumulator. -/
theorem step_dv14_sep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .sbk = WSym.sep :: xs) :
    TM2.step wProgram (wcfg .dv14 w s)
      = some (wcfg .dv14 { w with sym := some WSym.sep }
          (Function.update (Function.update (Function.update s .sbk xs) .cand
            (WSym.sep :: s .cand)) .str (WSym.tok Tok.u :: s .str))) := by
  show some (TM2.stepAux (wProgram .dv14) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, beq_self_eq_true, Bool.cond_true,
    Function.update_of_ne (by decide : WStk.cand ≠ WStk.sbk),
    Function.update_of_ne (by decide : WStk.str ≠ WStk.sbk),
    Function.update_of_ne (by decide : WStk.str ≠ WStk.cand)]
  rfl

theorem step_dv14_other (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .sbk = x :: xs) (hx : x ≠ WSym.sep) :
    TM2.step wProgram (wcfg .dv14 w s)
      = some (wcfg .dv14 { w with sym := some x }
          (Function.update (Function.update s .sbk xs) .cand (x :: s .cand))) := by
  show some (TM2.stepAux (wProgram .dv14) w s) = _
  have hb : ((some x == some WSym.sep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, hb,
    Function.update_of_ne (by decide : WStk.cand ≠ WStk.sbk)]
  rfl

/-! ## The identity accumulator, written as the declaration records go back

The driver hands the declaration records back to the frame one symbol at a time, and writes one
clear bit of the next rule's own accumulator per record it passes. That accumulator is
`Obligation.joinStart`'s serialization — `zeroStore_syms` — so no rule's fold has to be given its
starting point from outside. -/

/-- One separator a record: a store's separators count its records. -/
theorem storeSyms_count_sep (rs : List (List Tok)) :
    (storeSyms rs).count WSym.sep = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h0 : (r.map WSym.tok).count WSym.sep = 0 := by
      rw [List.count_eq_zero]
      intro hx
      obtain ⟨t, _, ht⟩ := List.mem_map.1 hx
      exact absurd ht (by simp)
    rw [storeSyms, List.flatMap_cons, ← storeSyms, List.count_append, recSyms,
      List.count_append, h0, ih, List.length_cons]
    simp
    omega

/-- **The records back, and the identity written.** Everything parked on the scan stack goes back
onto the frame in order, and one clear bit lands on the store stack for each record separator that
passes — so what the next rule's fold starts from is built by the same pass that restores the
frame. -/
theorem dv14_run : ∀ (xs ca st : List WSym) (w : WSt)
    (ky kb cb ou ob np pb : List WSym),
    ∃ (w' : WSt), RunsTo wProgram (xs.length + 1)
      (wcfg .dv14 w (wska ky kb st xs ca cb ou ob np pb))
      (wcfg .lp0 w' (wska ky kb
        (List.replicate (xs.count WSym.sep) (WSym.tok Tok.u) ++ st) [] (xs.reverse ++ ca)
        cb ou ob np pb)) := by
  intro xs
  induction xs with
  | nil =>
    intro ca st w ky kb cb ou ob np pb
    refine ⟨{ w with sym := none }, ?_⟩
    have h := step_dv14_nil w (wska ky kb st [] ca cb ou ob np pb) (wska_at_sbk ..)
    simpa only [List.length_nil, Nat.zero_add, List.count_nil, List.replicate_zero,
      List.nil_append, List.reverse_nil] using RunsTo.one h
  | cons x xs ih =>
    intro ca st w ky kb cb ou ob np pb
    by_cases hx : x = WSym.sep
    · subst hx
      obtain ⟨w', hrest⟩ := ih (WSym.sep :: ca) (WSym.tok Tok.u :: st)
        { w with sym := some WSym.sep } ky kb cb ou ob np pb
      refine ⟨w', ?_⟩
      have h := step_dv14_sep w (wska ky kb st (WSym.sep :: xs) ca cb ou ob np pb) xs
        (wska_at_sbk ..)
      simp only [wska_at_cand, wska_at_str, wska_sbk, wska_cand, wska_str] at h
      have hchain := RunsTo.trans (RunsTo.one h) hrest
      have hcount : (WSym.sep :: xs).count WSym.sep = xs.count WSym.sep + 1 := by
        rw [List.count_cons]
        simp
      have harith : (WSym.sep :: xs).length + 1 = 1 + (xs.length + 1) := by
        rw [List.length_cons]; omega
      rw [harith, hcount, List.replicate_succ', List.append_assoc, List.cons_append,
        List.nil_append, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      exact hchain
    · obtain ⟨w', hrest⟩ := ih (x :: ca) st { w with sym := some x } ky kb cb ou ob np pb
      refine ⟨w', ?_⟩
      have h := step_dv14_other w (wska ky kb st (x :: xs) ca cb ou ob np pb) x xs
        (wska_at_sbk ..) hx
      simp only [wska_at_cand, wska_sbk, wska_cand] at h
      have hchain := RunsTo.trans (RunsTo.one h) hrest
      have hcount : (x :: xs).count WSym.sep = xs.count WSym.sep := by
        rw [List.count_cons]
        simp [hx]
      have harith : (x :: xs).length + 1 = 1 + (xs.length + 1) := by
        rw [List.length_cons]; omega
      rw [harith, hcount, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      exact hchain

/-! ## One turn of the driver

Three passes make a turn. The **dig** parks the declaration records and the frozen table, drops
the rule just run from the record store, and moves the rules still to run aside, which brings the
list's own count to the top of the frame. The **turn** reads one unit of that count, prepends the
records the rule's serializer just wrote to the accumulator, and rebuilds the frame with the next
rule's identity accumulator written on the way. The **finish** reads the count spent, lays the
whole accumulator on the store stack and hands the frame back. -/

/-- Tokens are never a mark: the rules still to run cannot hide the driver's own. -/
theorem map_tok_ne_mark (ts : List Tok) (m : WSym) (hm : ∀ t : Tok, m ≠ WSym.tok t) :
    ∀ x ∈ ts.map WSym.tok, x ≠ m := by
  intro x hx
  obtain ⟨t, _, ht⟩ := List.mem_map.1 hx
  rw [← ht]
  exact fun hc => (hm t) hc.symm

/-- **The dig**: from the serializer's own exit to the count, with the spent rule dropped. -/
theorem driverDig_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (source pop : Nat) (st rsy rest : List WSym) (w : WSt)
    (hrsy : ∀ x ∈ rsy, x ≠ WSym.pmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ (stateStore states).length + (edgeStore A.edges).length + rsy.length
            + ((encNat source ++ encNat pop).map WSym.tok).length + 5 ∧
      RunsTo wProgram j
        (wcfg .dr0 w (wska [] [] st []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat source ++ encNat pop).map WSym.tok
              ++ (WSym.tok Tok.s :: (rsy ++ WSym.pmark :: rest))))) [] [] [] [] []))
        (wcfg .dv4 w' (wska [] [] st (stateStore states).reverse rest rsy.reverse []
          (edgeStore A.edges).reverse [] [])) := by
  have hsplit : (encNat source ++ encNat pop).map WSym.tok
        ++ (WSym.tok Tok.s :: (rsy ++ WSym.pmark :: rest))
      = (encNat source).map WSym.tok
          ++ ((encNat pop).map WSym.tok
            ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest))) := by
    simp only [List.map_append, List.append_assoc, encNat_zero_map, List.singleton_append]
  rw [hsplit]
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.dr0)
    (cont := WLbl.dr1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
      ++ ((encNat pop).map WSym.tok
        ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest))))) w
    (wska [] [] st []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat source).map WSym.tok
          ++ ((encNat pop).map WSym.tok
            ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)))))) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.dr1)
    (cont := WLbl.dr2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_ssep _)
    ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
      ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)))) w0
    (wska [] [] st (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: ((encNat source).map WSym.tok
        ++ ((encNat pop).map WSym.tok
          ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest))))) [] [] [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := dropNum_run (src := WStk.cand) (self := WLbl.dr2) (cont := WLbl.dr3) rfl
    source _ w1
    (wska [] [] st (stateStore states).reverse
      ((encNat source).map WSym.tok ++ ((encNat pop).map WSym.tok
        ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)))) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_cand] at h2
  obtain ⟨w3, h3⟩ := dropNum_run (src := WStk.cand) (self := WLbl.dr3) (cont := WLbl.dr4) rfl
    pop _ w2
    (wska [] [] st (stateStore states).reverse
      ((encNat pop).map WSym.tok ++ ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)))
      [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_cand] at h3
  obtain ⟨w4, h4⟩ := dropNum_run (src := WStk.cand) (self := WLbl.dr4) (cont := WLbl.dv2) rfl
    0 _ w3
    (wska [] [] st (stateStore states).reverse
      ((encNat 0).map WSym.tok ++ (rsy ++ WSym.pmark :: rest)) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_cand] at h4
  have h5 := scanUntil_run (m := WSym.pmark) (src := WStk.cand) (dst := WStk.cbk)
    (self := WLbl.dv2) (cont := WLbl.dv3) rfl (by decide) rsy (WSym.pmark :: rest) w4
    (wska [] [] st (stateStore states).reverse (rsy ++ WSym.pmark :: rest) [] []
      (edgeStore A.edges).reverse [] []) rfl hrsy (by intro y hy; simp at hy; exact hy.symm)
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h5
  have h6 := step_dv3 { w4 with sym := some WSym.pmark }
    (wska [] [] st (stateStore states).reverse (WSym.pmark :: rest) rsy.reverse []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand, List.head?_cons, List.tail_cons] at h6
  refine ⟨_, _, ?_, RunsTo.trans h0 (RunsTo.trans h1 (RunsTo.trans h2 (RunsTo.trans h3
    (RunsTo.trans h4 (RunsTo.trans h5 (RunsTo.one h6))))))⟩
  have hsp : ((encNat source ++ encNat pop).map WSym.tok).length = source + pop + 2 := by
    simp only [List.length_map, List.length_append, encNat, List.length_replicate,
      List.length_singleton]
    omega
  rw [hsp]
  omega

/-- **A symbol parked**: one taken off a stack and pushed onto another, which is how a mark is
remembered across the passes that rebuild the frame around it. -/
theorem step_park {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = TM2.Stmt.pop src (fun w v => { w with sym := v })
      (TM2.Stmt.push dst (fun w => w.sym.getD WSym.ssep) (TM2.Stmt.goto fun _ => cont)))
    (hne : src ≠ dst) (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s src = x :: xs) :
    TM2.step wProgram (wcfg self w s)
      = some (wcfg cont { w with sym := some x }
          (Function.update (Function.update s src xs) dst (x :: s dst))) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.getD_some,
    Function.update_of_ne (Ne.symm hne)]
  rfl

/-- **The list spent, dispatched**: the end of what the driver carries halts it as before. -/
theorem step_dfm_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .dfm w s) = some (wcfg .df4 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .dfm) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil, Option.isNone_none,
    Bool.cond_true]
  rw [upd_self h]
  rfl

/-- Anything but the round's mark, and the driver halts as before, the symbol left in place. -/
theorem step_dfm_other (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.xmark) :
    TM2.step wProgram (wcfg .dfm w s) = some (wcfg .df4 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .dfm) w s) = _
  have hb : ((some x == some WSym.xmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, hb, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

/-- **The round's mark**, and the records and the snapshot are handed to the union loop instead.
The mark itself stays where it was. -/
theorem step_dfm_round (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.xmark :: xs) :
    TM2.step wProgram (wcfg .dfm w s)
      = some (wcfg .rn0 { w with sym := some WSym.xmark } s) := by
  show some (TM2.stepAux (wProgram .dfm) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, beq_self_eq_true, Bool.cond_true, Function.update_idem,
    Function.update_self]
  rw [← h, upd_id]
  rfl

/-- `xfer_run` with the state it ends in hidden, so a chain of transfers reads as the frame work
it is. -/
theorem xfer_cfg {src dst : WStk} {self cont : WLbl} {upd : WSt → WSt}
    (hL : wProgram self = xfer src dst self cont upd) (hne : src ≠ dst)
    (xs : List WSym) (w : WSt) (s : WStk → List WSym) (h : s src = xs) :
    ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
      (wcfg cont w' (Function.update (Function.update s src []) dst (xs.reverse ++ s dst))) :=
  ⟨_, xfer_run hL hne xs w s h⟩

/-- **The entry.** The declaration records and the frozen table are parked; the rules are moved
aside **twice** — one copy for the driver to consume, one written back below everything the driver
touches, with the list's own count kept above it, so what survives a round is a canonical counted
rule list and no fresh copy has to be supplied; and the working count is put back below the mark
that says what to do when the list is spent.

Nothing in the kept copy is Lean-computed: it is the input's own bytes, moved. -/
theorem driverSetup_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (n : Nat) (rsy : List WSym) (mk : WSym) (trailer : List WSym) (w : WSt)
    (hrsy : ∀ x ∈ rsy, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleListSetupBound (stateStore states).length (edgeStore A.edges).length
            rsy.length n ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: mk :: trailer))))
          [] [] [] [] []))
        (wcfg .dv4 w' (wska [] [] [] (stateStore states).reverse
          ((encNat n).map WSym.tok ++ (WSym.ssep :: mk
            :: ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: trailer))))
          rsy.reverse [] (edgeStore A.edges).reverse [] [])) := by
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.dv0)
    (cont := WLbl.dv1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (edgeStore A.edges ++ WSym.ssep :: ((encNat n).map WSym.tok
      ++ (rsy ++ WSym.ssep :: mk :: trailer))) w
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: mk :: trailer)))) [] [] [] [] [])
    rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.dv1)
    (cont := WLbl.ds2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_ssep _)
    ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: mk :: trailer)) w0
    (wska [] [] [] (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: ((encNat n).map WSym.tok
        ++ (rsy ++ WSym.ssep :: mk :: trailer))) [] [] [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.ds2)
    (cont := WLbl.ds3) rfl (by decide) n (rsy ++ WSym.ssep :: mk :: trailer) w1
    (wska [] [] [] (stateStore states).reverse
      ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: mk :: trailer)) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h2
  -- the rules moved aside twice: one copy to run, one to keep
  obtain ⟨w3, h3⟩ := scanStore2_run (src := WStk.cand) (d1 := WStk.cbk) (d2 := WStk.npre)
    (self := WLbl.ds3) (cont := WLbl.ds4) rfl (by decide) (by decide) (by decide) rsy hrsy
    (mk :: trailer) w2
    (wska [] ((encNat n).map WSym.tok).reverse [] (stateStore states).reverse
      (rsy ++ WSym.ssep :: mk :: trailer) [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cbk, wska_at_npre, wska_cand, wska_cbk, wska_npre, List.append_nil] at h3
  -- the mark parked
  have h4 := step_park (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.ds4)
    (cont := WLbl.ds5) rfl (by decide) w3
    (wska [] ((encNat n).map WSym.tok).reverse [] (stateStore states).reverse (mk :: trailer)
      rsy.reverse [] (edgeStore A.edges).reverse rsy.reverse []) mk trailer (wska_at_cand ..)
  simp only [wska_at_pbk, wska_cand, wska_pbk] at h4
  -- the kept copy written below everything the driver touches
  have h5 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.ds5) (L' := WLbl.ds6) rfl
    { w3 with sym := some mk }
    (wska [] ((encNat n).map WSym.tok).reverse [] (stateStore states).reverse trailer
      rsy.reverse [] (edgeStore A.edges).reverse rsy.reverse [mk])
  simp only [wska_at_cand, wska_cand] at h5
  obtain ⟨w6, h6⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.cand) (self := WLbl.ds6)
    (cont := WLbl.ds7) (upd := fun w => { w with sym := none }) rfl (by decide) rsy.reverse
    { w3 with sym := some mk }
    (wska [] ((encNat n).map WSym.tok).reverse [] (stateStore states).reverse
      (WSym.ssep :: trailer) rsy.reverse [] (edgeStore A.edges).reverse rsy.reverse [mk]) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse] at h6
  have h7 := xfer2_run (src := WStk.kbk) (d1 := WStk.cand) (d2 := WStk.npre) (self := WLbl.ds7)
    (cont := WLbl.ds8) (upd := fun w => { w with sym := none }) rfl (by decide) (by decide)
    (by decide) ((encNat n).map WSym.tok).reverse w6
    (wska [] ((encNat n).map WSym.tok).reverse [] (stateStore states).reverse
      (rsy ++ WSym.ssep :: trailer) rsy.reverse [] (edgeStore A.edges).reverse [] [mk]) rfl
  simp only [wska_at_cand, wska_at_npre, wska_kbk, wska_cand, wska_npre, List.reverse_reverse,
    List.append_nil] at h7
  obtain ⟨w8, h8⟩ := xfer_cfg (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.ds8)
    (cont := WLbl.ds9) (upd := fun w => { w with sym := none }) rfl (by decide) [mk]
    ((fun w : WSt => { w with sym := none }) { w6 with sym := none })
    (wska [] [] [] (stateStore states).reverse
      ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: trailer)) rsy.reverse []
      (edgeStore A.edges).reverse ((encNat n).map WSym.tok) [mk]) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at h8
  have h9 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.ds9) (L' := WLbl.ds10) rfl
    w8
    (wska [] [] [] (stateStore states).reverse
      (mk :: ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: trailer))) rsy.reverse []
      (edgeStore A.edges).reverse ((encNat n).map WSym.tok) [])
  simp only [wska_at_cand, wska_cand] at h9
  -- and the working count turned around and put back
  obtain ⟨w10, h10⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.pbk) (self := WLbl.ds10)
    (cont := WLbl.ds11) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat n).map WSym.tok) w8
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: mk :: ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: trailer)))
      rsy.reverse [] (edgeStore A.edges).reverse ((encNat n).map WSym.tok) []) rfl
  simp only [wska_at_pbk, wska_npre, wska_pbk, List.append_nil] at h10
  obtain ⟨w11, h11⟩ := xfer_cfg (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.ds11)
    (cont := WLbl.dv4) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat n).map WSym.tok).reverse w10
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: mk :: ((encNat n).map WSym.tok ++ (rsy ++ WSym.ssep :: trailer)))
      rsy.reverse [] (edgeStore A.edges).reverse [] ((encNat n).map WSym.tok).reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse] at h11
  have c1 := RunsTo.trans h0 (RunsTo.trans h1 h2)
  have c2 := RunsTo.trans c1 (RunsTo.trans h3 (RunsTo.one h4))
  have c3 := RunsTo.trans c2 (RunsTo.trans (RunsTo.one h5) h6)
  have c4 := RunsTo.trans c3 (RunsTo.trans h7 h8)
  have c5 := RunsTo.trans c4 (RunsTo.trans (RunsTo.one h9) (RunsTo.trans h10 h11))
  refine ⟨_, _, ?_, c5⟩
  have hn : ((encNat n).map WSym.tok).reverse.length = n + 1 := by
    simp only [List.length_reverse, List.length_map, encNat, List.length_append,
      List.length_replicate, List.length_singleton]
  have hn' : ((encNat n).map WSym.tok).length = n + 1 := by
    simp only [List.length_map, encNat, List.length_append, List.length_replicate,
      List.length_singleton]
  have hrs : rsy.reverse.length = rsy.length := List.length_reverse ..
  have h1s : ([mk] : List WSym).length = 1 := rfl
  simp only [ruleListSetupBound]
  omega

/-- The declaration store's separators count the declarations. -/
theorem stateStore_count_sep (states : List (Nat ⊕ Nat)) :
    (stateStore states).count WSym.sep = states.length := by
  rw [stateStore, storeSyms_count_sep, List.length_map]

/-- **One turn**: one unit of the list's count read, the records the rule just produced prepended
to the accumulator, the frame rebuilt — and the next rule's identity accumulator written on the
store stack as the declaration records go back. -/
theorem driverTurn_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (m : Nat) (st acc rsy tail : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ 2 * m + 2 * st.length + rsy.length + (edgeStore A.edges).length
            + (stateStore states).length + 12 ∧
      RunsTo wProgram j
        (wcfg .dv4 w (wska [] [] st (stateStore states).reverse
          ((encNat (m + 1)).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) rsy.reverse []
          (edgeStore A.edges).reverse [] []))
        (wcfg .lp0 w' (wska [] [] (storeSyms [maskToks (maskFor states [])]) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (rsy ++ WSym.pmark
              :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail)))))) [] [] [] []
          [])) := by
  -- the count: one unit of it spent on this rule
  have h0 := step_dv4_u w
    (wska [] [] st (stateStore states).reverse
      ((encNat (m + 1)).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) rsy.reverse []
      (edgeStore A.edges).reverse [] [])
    ((encNat m).map WSym.tok ++ (acc ++ WSym.ssep :: tail))
    (by rw [wska_at_cand, encNat_succ_map, List.cons_append])
  simp only [wska_cand] at h0
  obtain ⟨w1, h1⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.dv5)
    (cont := WLbl.dv6) rfl (by decide) m (acc ++ WSym.ssep :: tail)
    { w with sym := some (WSym.tok Tok.u) }
    (wska [] [] st (stateStore states).reverse
      ((encNat m).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) rsy.reverse []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h1
  -- the records the rule just wrote, prepended to the accumulator
  obtain ⟨w2, h2⟩ := xfer_cfg (src := WStk.str) (dst := WStk.npre) (self := WLbl.dv6)
    (cont := WLbl.dv7) (upd := fun w => { w with sym := none }) rfl (by decide) st w1
    (wska [] ((encNat m).map WSym.tok).reverse st (stateStore states).reverse
      (acc ++ WSym.ssep :: tail) rsy.reverse [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_npre, wska_str, wska_npre, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.cand) (self := WLbl.dv7)
    (cont := WLbl.dv8) (upd := fun w => { w with sym := none }) rfl (by decide) st.reverse w2
    (wska [] ((encNat m).map WSym.tok).reverse [] (stateStore states).reverse
      (acc ++ WSym.ssep :: tail) rsy.reverse [] (edgeStore A.edges).reverse st.reverse []) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse] at h3
  -- and the frame rebuilt, mark and all
  obtain ⟨w4, h4⟩ := xfer_cfg (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.dv8)
    (cont := WLbl.dv9) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat m).map WSym.tok).reverse w3
    (wska [] ((encNat m).map WSym.tok).reverse [] (stateStore states).reverse
      (st ++ (acc ++ WSym.ssep :: tail)) rsy.reverse [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse] at h4
  have h5 := step_pushc (k := WStk.cand) (x := WSym.pmark) (L := WLbl.dv9) (L' := WLbl.dv10) rfl
    w4
    (wska [] [] [] (stateStore states).reverse
      ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))) rsy.reverse []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h5
  obtain ⟨w6, h6⟩ := xfer_cfg (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.dv10)
    (cont := WLbl.dv11) (upd := fun w => { w with sym := none }) rfl (by decide) rsy.reverse w4
    (wska [] [] [] (stateStore states).reverse
      (WSym.pmark :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))))
      rsy.reverse [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse] at h6
  have h7 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.dv11) (L' := WLbl.dv12) rfl
    w6
    (wska [] [] [] (stateStore states).reverse
      (rsy ++ WSym.pmark :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail)))) []
      [] (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h7
  obtain ⟨w8, h8⟩ := xfer_cfg (src := WStk.obk) (dst := WStk.cand) (self := WLbl.dv12)
    (cont := WLbl.dv13) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse w6
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: (rsy ++ WSym.pmark
        :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))))) []
      [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse] at h8
  have h9 := step_dv13 w8
    (wska [] [] [] (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: (rsy ++ WSym.pmark
        :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))))) [] [] [] [] [])
  simp only [wska_at_cand, wska_at_str, wska_cand, wska_str] at h9
  -- the declaration records back, and with them the identity accumulator
  obtain ⟨w10, h10⟩ := dv14_run (stateStore states).reverse
    (WSym.ssep :: (edgeStore A.edges ++ WSym.ssep :: (rsy ++ WSym.pmark
      :: ((encNat m).map WSym.tok ++ (st ++ (acc ++ WSym.ssep :: tail))))))
    [WSym.sep] w8 [] [] [] [] [] [] []
  rw [List.count_reverse, stateStore_count_sep, List.reverse_reverse, ← zeroStore_syms] at h10
  have c1 := RunsTo.trans (RunsTo.one h0) h1
  have c2 := RunsTo.trans c1 (RunsTo.trans h2 h3)
  have c3 := RunsTo.trans c2 (RunsTo.trans h4 (RunsTo.one h5))
  have c4 := RunsTo.trans c3 (RunsTo.trans h6 (RunsTo.one h7))
  have c5 := RunsTo.trans c4 (RunsTo.trans h8 (RunsTo.trans (RunsTo.one h9) h10))
  refine ⟨_, _, ?_, c5⟩
  have hm : ((encNat m).map WSym.tok).reverse.length = m + 1 := by
    simp only [List.length_reverse, List.length_map, encNat, List.length_append,
      List.length_replicate, List.length_singleton]
  have hsm : ((stateStore states).reverse).length = (stateStore states).length :=
    List.length_reverse ..
  have hrs : rsy.reverse.length = rsy.length := List.length_reverse ..
  have hsl : ((edgeStore A.edges).reverse).length = (edgeStore A.edges).length :=
    List.length_reverse ..
  have hst : st.reverse.length = st.length := List.length_reverse ..
  omega

/-- **The list spent, dug out**: the count's terminator read without a rule being touched, the
records last written prepended, and the whole accumulator moved aside — up to the dispatch that
decides whether a round follows. The frozen snapshot and the declaration records are still
parked, which is exactly what the round's transfer needs. -/
theorem driverFinishDig_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (st acc tail : List WSym) (w : WSt) (hacc : ∀ x ∈ st ++ acc, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleListDigBound st.length (st ++ acc).length ∧
      RunsTo wProgram j
        (wcfg .dv4 w (wska [] [] st (stateStore states).reverse
          ((encNat 0).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) [] []
          (edgeStore A.edges).reverse [] []))
        (wcfg .dfm w' (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse tail [] []
          (edgeStore A.edges).reverse (st ++ acc).reverse [])) := by
  have h0 := step_dv4_s w
    (wska [] [] st (stateStore states).reverse
      ((encNat 0).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) [] []
      (edgeStore A.edges).reverse [] []) (acc ++ WSym.ssep :: tail)
    (by rw [wska_at_cand, encNat_zero_map, List.singleton_append])
  obtain ⟨w1, h1⟩ := moveNum_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.df0)
    (cont := WLbl.df1) rfl (by decide) 0 (acc ++ WSym.ssep :: tail)
    { w with sym := some (WSym.tok Tok.s) }
    (wska [] [] st (stateStore states).reverse
      ((encNat 0).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil, encNat_zero_map,
    List.reverse_cons, List.reverse_nil, List.nil_append] at h1
  obtain ⟨w2, h2⟩ := xfer_cfg (src := WStk.str) (dst := WStk.npre) (self := WLbl.df1)
    (cont := WLbl.df2) (upd := fun w => { w with sym := none }) rfl (by decide) st w1
    (wska [] [WSym.tok Tok.s] st (stateStore states).reverse (acc ++ WSym.ssep :: tail) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_npre, wska_str, wska_npre, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.cand) (self := WLbl.df2)
    (cont := WLbl.df3) (upd := fun w => { w with sym := none }) rfl (by decide) st.reverse w2
    (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse (acc ++ WSym.ssep :: tail) [] []
      (edgeStore A.edges).reverse st.reverse []) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse] at h3
  obtain ⟨w4, h4⟩ := scanStore_run (src := WStk.cand) (dst := WStk.npre) (self := WLbl.df3)
    (cont := WLbl.dfm) rfl (by decide) (st ++ acc) hacc tail w3
    (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse (st ++ (acc ++ WSym.ssep :: tail))
      [] [] (edgeStore A.edges).reverse [] [])
    (by rw [wska_at_cand, List.append_assoc])
  simp only [wska_at_npre, wska_cand, wska_npre, List.append_nil] at h4
  refine ⟨_, _, ?_, RunsTo.trans (RunsTo.one h0) (RunsTo.trans h1 (RunsTo.trans h2
    (RunsTo.trans h3 h4)))⟩
  have hst : st.reverse.length = st.length := List.length_reverse ..
  simp only [ruleListDigBound]
  omega

/-- **And the driver's own halt**: the whole accumulator laid on the store stack and the frame —
the declaration records, the frozen table, the list's exhausted count and what it carries below
them — handed back. Taken when the head of what it carries is not the round's mark. -/
theorem driverFinishEnd_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (cst tail : List WSym) (w : WSt) (htl : ∀ y ∈ tail.head?, y ≠ WSym.xmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleListHaltBound (stateStore states).length (edgeStore A.edges).length cst.length ∧
      RunsTo wProgram j
        (wcfg .dfm w (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse tail [] []
          (edgeStore A.edges).reverse cst.reverse []))
        (whlt w' (wska [] [] cst []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (WSym.tok Tok.s :: tail))) [] [] [] [] [])) := by
  obtain ⟨wd, hd⟩ : ∃ wd, TM2.step wProgram
      (wcfg .dfm w (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse tail [] []
        (edgeStore A.edges).reverse cst.reverse []))
      = some (wcfg .df4 wd (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse tail [] []
        (edgeStore A.edges).reverse cst.reverse [])) := by
    cases tail with
    | nil =>
      exact ⟨_, step_dfm_nil w
        (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse ([] : List WSym) [] []
          (edgeStore A.edges).reverse cst.reverse []) (wska_at_cand ..)⟩
    | cons y ys =>
      exact ⟨_, step_dfm_other w
        (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse (y :: ys) [] []
          (edgeStore A.edges).reverse cst.reverse []) y ys (wska_at_cand ..)
        (htl y (by simp))⟩
  obtain ⟨w5, h5⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.str) (self := WLbl.df4)
    (cont := WLbl.df5) (upd := fun w => { w with sym := none }) rfl (by decide)
    cst.reverse wd
    (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse tail [] []
      (edgeStore A.edges).reverse cst.reverse []) rfl
  simp only [wska_at_str, wska_npre, wska_str, List.reverse_reverse, List.append_nil] at h5
  obtain ⟨w6, h6⟩ := xfer_cfg (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.df5)
    (cont := WLbl.df6) (upd := fun w => { w with sym := none }) rfl (by decide)
    [WSym.tok Tok.s] w5
    (wska [] [WSym.tok Tok.s] cst (stateStore states).reverse tail [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at h6
  obtain ⟨w7, h7⟩ := xfer_cfg (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.df6)
    (cont := WLbl.df7) (upd := fun w => { w with sym := none }) rfl (by decide) [] w6
    (wska [] [] cst (stateStore states).reverse (WSym.tok Tok.s :: tail) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_nil, List.nil_append] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.df7) (L' := WLbl.df8) rfl
    w7
    (wska [] [] cst (stateStore states).reverse (WSym.tok Tok.s :: tail) [] []
      (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h8
  obtain ⟨w9, h9⟩ := xfer_cfg (src := WStk.obk) (dst := WStk.cand) (self := WLbl.df8)
    (cont := WLbl.df9) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse w7
    (wska [] [] cst (stateStore states).reverse
      (WSym.ssep :: WSym.tok Tok.s :: tail) [] [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse] at h9
  have h10 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.df9) (L' := WLbl.df10) rfl
    w9
    (wska [] [] cst (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep :: WSym.tok Tok.s :: tail) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h10
  obtain ⟨w11, h11⟩ := xfer_cfg (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.df10)
    (cont := WLbl.df11) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse w9
    (wska [] [] cst (stateStore states).reverse
      (WSym.ssep :: (edgeStore A.edges ++ WSym.ssep :: WSym.tok Tok.s :: tail)) [] [] [] [] [])
    rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h11
  have h12 := step_hlt (L := WLbl.df11) rfl w11
    (wska [] [] cst []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: WSym.tok Tok.s :: tail)) [] [] [] [] [])
  have c1 := RunsTo.trans (RunsTo.one hd) (RunsTo.trans h5 h6)
  have c2 := RunsTo.trans c1 (RunsTo.trans h7 (RunsTo.one h8))
  have c3 := RunsTo.trans c2 (RunsTo.trans h9 (RunsTo.one h10))
  have c4 := RunsTo.trans c3 (RunsTo.trans h11 (RunsTo.one h12))
  refine ⟨_, _, ?_, c4⟩
  have hsm : ((stateStore states).reverse).length = (stateStore states).length :=
    List.length_reverse ..
  have hsl : ((edgeStore A.edges).reverse).length = (edgeStore A.edges).length :=
    List.length_reverse ..
  have hac : cst.reverse.length = cst.length := List.length_reverse ..
  have h1s : ([WSym.tok Tok.s] : List WSym).length = 1 := rfl
  have h0s : ([] : List WSym).length = 0 := rfl
  simp only [ruleListHaltBound]
  omega

/-- **The list spent, end to end**, when no round follows. -/
theorem driverFinish_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (st acc tail : List WSym) (w : WSt) (hacc : ∀ x ∈ st ++ acc, x ≠ WSym.ssep)
    (htl : ∀ y ∈ tail.head?, y ≠ WSym.xmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ ruleListFinishBound (stateStore states).length (edgeStore A.edges).length
            (st ++ acc).length st.length ∧
      RunsTo wProgram j
        (wcfg .dv4 w (wska [] [] st (stateStore states).reverse
          ((encNat 0).map WSym.tok ++ (acc ++ WSym.ssep :: tail)) [] []
          (edgeStore A.edges).reverse [] []))
        (whlt w' (wska [] [] (st ++ acc) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (WSym.tok Tok.s :: tail))) [] [] [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := driverFinishDig_run states A st acc tail w hacc
  obtain ⟨j2, w2, hj2, h2⟩ := driverFinishEnd_run states A (st ++ acc) tail w1 htl
  refine ⟨j1 + j2, w2, ?_, RunsTo.trans h1 h2⟩
  simp only [ruleListFinishBound]
  omega

/-! ## The whole list

One turn a rule, against the same frozen table, with the records each rule's serializer writes
prepended to an accumulator the frame carries between turns. Nothing separates one rule's bytes
from the next: the rule's **own** target count is what ends it, and the driver's mark is what
tells the accumulator from the rules still to run. -/

/-- A store of edges is a store of each part. -/
theorem edgeStore_append (es fs : List (Edge (Nat ⊕ Nat) Nat)) :
    edgeStore (es ++ fs) = edgeStore es ++ edgeStore fs := by
  rw [edgeStore, edgeStore, edgeStore, List.map_append, storeSyms, storeSyms, storeSyms,
    List.flatMap_append]

/-- **The counted rule list, driven.** The invariant is stated for an arbitrary suffix of the
list, arbitrary records already written and an arbitrary accumulator, which is what makes it an
induction: each turn reads one unit of the list's count, runs exactly one rule, and prepends what
that rule proposed. -/
theorem ruleList_loop (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (RB SC RS CT HD AC : Nat) :
    ∀ (rs : List (Rule Nat Nat)) (pend acc : List (Edge (Nat ⊕ Nat) Nat))
      (tail : List WSym) (w : WSt),
      (∀ r ∈ rs, ruleRuns states A RB SC r) →
      (∀ r ∈ rs, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD) →
      rs.length ≤ CT →
      ((rs.flatMap encRule).map WSym.tok).length ≤ RS →
      (edgeStore pend).length ≤ SC →
      (edgeStore pend).length + (edgeStore acc).length + rs.length * SC ≤ AC →
      (∀ e ∈ pend ++ acc, ∃ T, e.targets = Saturation.canon states T) →
      ∃ (j : Nat) (w' : WSt) (cands : List (Edge (Nat ⊕ Nat) Nat)),
        j ≤ ruleListLoopBound (stateStore states).length (edgeStore A.edges).length RS CT SC HD
              AC RB rs.length ∧
        RunsTo wProgram j
          (wcfg .dv4 w (wska [] [] (edgeStore pend) (stateStore states).reverse
            ((encNat rs.length).map WSym.tok ++ (edgeStore acc ++ WSym.ssep :: tail))
            ((rs.flatMap encRule).map WSym.tok).reverse [] (edgeStore A.edges).reverse [] []))
          (wcfg .dfm w' (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse tail [] []
            (edgeStore A.edges).reverse (edgeStore cands).reverse [])) ∧
        (∀ e, e ∈ cands ↔ e ∈ pend ∨ e ∈ acc
          ∨ ∃ r ∈ rs, ∃ T ∈ Obligation.ruleSets states A r,
              e = ⟨Sum.inl r.source, r.pop, T⟩) ∧
        (∀ e ∈ cands, ∃ T, e.targets = Saturation.canon states T) ∧
        (edgeStore cands).length ≤ AC := by
  intro rs
  induction rs with
  | nil =>
    intro pend acc tail w _ _ _ _ hSC hAC hcan
    obtain ⟨j, w', hj, hrun⟩ := driverFinishDig_run states A (edgeStore pend) (edgeStore acc)
      tail w
      (by
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact storeSyms_no_ssep _ x h
        · exact storeSyms_no_ssep _ x h)
    refine ⟨j, w', pend ++ acc, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, ruleListLoopBound]
      simp only [ruleListDigBound] at hj ⊢
      simp only [List.length_nil, Nat.zero_mul] at hAC
      have hlen : (edgeStore pend ++ edgeStore acc).length
          = (edgeStore pend).length + (edgeStore acc).length := List.length_append ..
      omega
    · rw [edgeStore_append]
      simpa only [List.length_nil, List.flatMap_nil, List.map_nil, List.reverse_nil] using hrun
    · intro e
      rw [List.mem_append]
      simp only [List.not_mem_nil, false_and, exists_false, or_false]
    · exact hcan
    · rw [edgeStore_append, List.length_append]
      simp only [List.length_nil, Nat.zero_mul] at hAC
      omega
  | cons r rs ih =>
    intro pend acc tail w hrule hHD hCT hRS hSC hAC hcan
    -- the turn: one unit of the count, the records prepended, the frame rebuilt
    obtain ⟨j1, w1, hj1, h1⟩ := driverTurn_run states A rs.length (edgeStore pend)
      (edgeStore acc) (((r :: rs).flatMap encRule).map WSym.tok) tail w
    -- the rule itself, against the same frozen table
    have hsplit : (((r :: rs).flatMap encRule).map WSym.tok)
        = (encRule r).map WSym.tok ++ ((rs.flatMap encRule).map WSym.tok) := by
      rw [List.flatMap_cons, List.map_append]
    set trailer := ((rs.flatMap encRule).map WSym.tok) ++ WSym.pmark
      :: ((encNat rs.length).map WSym.tok
        ++ (edgeStore pend ++ (edgeStore acc ++ WSym.ssep :: tail))) with htrailer
    have hne : trailer ≠ [] := by
      rw [htrailer]
      cases (rs.flatMap encRule).map WSym.tok with
      | nil => simp
      | cons x xs => simp
    have hhd : ∀ y ∈ trailer.head?, y ≠ WSym.hmark := by
      rw [htrailer]
      cases hrl : (rs.flatMap encRule).map WSym.tok with
      | nil =>
        intro y hy
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [← hy]
        decide
      | cons x xs =>
        intro y hy
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        have hx : x ∈ (rs.flatMap encRule).map WSym.tok := by rw [hrl]; simp
        exact hy ▸ map_tok_ne_mark _ WSym.hmark (by intro t hc; exact absurd hc (by simp)) x hx
    obtain ⟨j2, w2, cands, hj2, h2, hmem2, hsc2, hcan2⟩ :=
      hrule r (by simp) trailer w1 hne hhd
    -- and the dig that brings the count back to the top of the frame
    obtain ⟨j3, w3, hj3, h3⟩ := driverDig_run states A r.source r.pop (edgeStore cands)
      ((rs.flatMap encRule).map WSym.tok)
      ((encNat rs.length).map WSym.tok ++ (edgeStore pend ++ (edgeStore acc ++ WSym.ssep :: tail)))
      w2 (map_tok_ne_mark _ WSym.pmark (by intro t hc; exact absurd hc (by simp)))
    -- the rest of the list
    obtain ⟨j4, w4, res, hj4, h4, hmem4, hcan4, hsz4⟩ := ih cands (pend ++ acc) tail w3
      (fun r' hr' => hrule r' (by simp [hr'])) (fun r' hr' => hHD r' (by simp [hr']))
      (by simp only [List.length_cons] at hCT; omega)
      (by
        rw [hsplit, List.length_append] at hRS
        omega)
      hsc2
      (by
        rw [edgeStore_append, List.length_append]
        simp only [List.length_cons, Nat.succ_mul] at hAC
        omega)
      (by
        intro e he
        rcases List.mem_append.1 he with h | h
        · obtain ⟨_, _, T, hT⟩ := hcan2 e h
          exact ⟨T, hT⟩
        · exact hcan e h)
    refine ⟨j1 + (j2 + (j3 + j4)), w4, res, ?_, ?_, ?_, hcan4, hsz4⟩
    · -- the charges: one turn, one rule, one dig, and the rest of the list
      have hturn : j1 ≤ 2 * CT + 2 * SC + RS + (edgeStore A.edges).length
          + (stateStore states).length + 12 := by
        have h1' : (((r :: rs).flatMap encRule).map WSym.tok).length ≤ RS := hRS
        have h2' : rs.length ≤ CT := by simp only [List.length_cons] at hCT; omega
        omega
      have hdig : j3 ≤ (stateStore states).length + (edgeStore A.edges).length
          + RS + HD + 5 := by
        have h1' : ((rs.flatMap encRule).map WSym.tok).length ≤ RS := by
          rw [hsplit, List.length_append] at hRS
          omega
        have h2' : ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD :=
          hHD r (by simp)
        omega
      simp only [List.length_cons, ruleListLoopBound, Nat.succ_mul, ruleListStepBound]
        at hj4 ⊢
      omega
    · rw [List.length_cons, hsplit]
      rw [hsplit, List.append_assoc] at h1
      have h1' := h1
      rw [← htrailer] at h1'
      have hassoc : edgeStore (pend ++ acc) = edgeStore pend ++ edgeStore acc :=
        edgeStore_append ..
      rw [hassoc, List.append_assoc] at h4
      exact RunsTo.trans h1' (RunsTo.trans h2 (RunsTo.trans h3 h4))
    · intro e
      rw [hmem4]
      constructor
      · rintro (he | he | ⟨r', hr', hT⟩)
        · obtain ⟨T, hT, he'⟩ := (hmem2 e).1 he
          exact Or.inr (Or.inr ⟨r, by simp, T, hT, he'⟩)
        · rcases List.mem_append.1 he with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨r', by simp [hr'], hT⟩)
      · rintro (he | he | ⟨r', hr', T, hT, he'⟩)
        · exact Or.inr (Or.inl (List.mem_append.2 (Or.inl he)))
        · exact Or.inr (Or.inl (List.mem_append.2 (Or.inr he)))
        · rcases List.mem_cons.1 hr' with hrr | hrr
          · exact Or.inl ((hmem2 e).2 ⟨T, hrr ▸ hT, hrr ▸ he'⟩)
          · exact Or.inr (Or.inr ⟨r', hrr, T, hT, he'⟩)

/-! ## The system's candidate store

From the canonical encoding of a counted rule list — the count, then the rules' own records, with
nothing between them — to the round's candidate edge store, the whole system run against one
frozen table, with the rule list itself kept. -/

/-- The round's candidates, by membership: each obligation set a rule's fold leaves gives the edge
the round proposes for that rule. -/
theorem mem_satCandidates_iff (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (e : Edge (Nat ⊕ Nat) Nat) :
    (∃ r ∈ sys.rules, ∃ T ∈ Obligation.ruleSets states A r,
        e = ⟨Sum.inl r.source, r.pop, T⟩)
      ↔ e ∈ Saturation.satCandidates states sys A := by
  rw [← Obligation.mem_satCandidatesDp_iff_mem_satCandidates hstates hroots,
    Obligation.satCandidatesDp, List.mem_flatMap]
  constructor
  · intro ⟨r, hr, T, hT, he⟩
    exact ⟨r, hr, List.mem_map.2 ⟨T, hT, he.symm⟩⟩
  · intro ⟨r, hr, hm⟩
    obtain ⟨T, hT, he⟩ := List.mem_map.1 hm
    exact ⟨r, hr, T, hT, he.symm⟩

/-- **The entry and the whole list, to the dispatch**: the part the halting driver and the round
share. The rule list is consumed rule by rule and comes back canonically encoded below the
accumulator, the frozen table and the declaration records are still parked, and the candidate
store is on the pending stack, reversed — which is what both continuations read. -/
theorem ruleList_prefix (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (sys : System Nat Nat) (RB SC HD : Nat) (mk : WSym) (trailer : List WSym) (w : WSt)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD) :
    ∃ (j : Nat) (w' : WSt) (cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ ruleListSetupBound (stateStore states).length (edgeStore A.edges).length
            ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length
          + ruleListLoopBound (stateStore states).length (edgeStore A.edges).length
              ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
              (sys.rules.length * SC) RB sys.rules.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ (WSym.ssep :: mk :: trailer)))) [] [] [] [] []))
        (wcfg .dfm w' (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse
          (mk :: ((encListWith encRule sys.rules).map WSym.tok ++ WSym.ssep :: trailer))
          [] [] (edgeStore A.edges).reverse (edgeStore cands).reverse [])) ∧
      (∀ e, e ∈ cands ↔ ∃ r ∈ sys.rules, ∃ T ∈ Obligation.ruleSets states A r,
        e = ⟨Sum.inl r.source, r.pop, T⟩) ∧
      (∀ e ∈ cands, ∃ T, e.targets = Saturation.canon states T) ∧
      (edgeStore cands).length ≤ sys.rules.length * SC := by
  have hlist : (encListWith encRule sys.rules).map WSym.tok
      = (encNat sys.rules.length).map WSym.tok
        ++ ((sys.rules.flatMap encRule).map WSym.tok) := by
    rw [encListWith, List.map_append]
  obtain ⟨j1, w1, hj1, h1⟩ := driverSetup_run states A sys.rules.length
    ((sys.rules.flatMap encRule).map WSym.tok) mk trailer w
    (map_tok_ne_mark _ WSym.ssep (by intro t hc; exact absurd hc (by simp)))
  obtain ⟨j2, w2, cands, hj2, h2, hmem, hcan, hsz⟩ := ruleList_loop states A RB SC
    ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length HD
    (sys.rules.length * SC) sys.rules [] []
    (mk :: ((encNat sys.rules.length).map WSym.tok
      ++ ((sys.rules.flatMap encRule).map WSym.tok ++ WSym.ssep :: trailer))) w1 hrule hHD
    (le_refl _) (le_refl _) (by simp [edgeStore, storeSyms]) (by simp [edgeStore, storeSyms])
    (by simp)
  refine ⟨j1 + j2, w2, cands, by omega, ?_,
    fun e => by rw [hmem]; simp only [List.not_mem_nil, false_or], hcan, hsz⟩
  rw [hlist, List.append_assoc]
  refine RunsTo.trans h1 ?_
  rw [List.append_assoc]
  simpa only [edgeStore, List.map_nil, storeSyms, List.flatMap_nil, List.nil_append] using h2

/-- **The counted rule-list driver.** The input is the declaration records, one frozen encoded
edge store, and the canonically encoded counted rule list, with a mark at the head of what follows
it and a trailer below that. Each rule is run in turn, against that same frozen table, from an
identity accumulator the machine writes itself; the records each rule's serializer produces are
prepended to an accumulator the frame carries; and the list's count — not a separator between
rules — says when to stop.

What it halts with is the system's candidate store on the store stack: every edge the round
proposes for every rule, and nothing else. The rule list comes back **canonically encoded** in the
frame: the driver consumes its working copy and keeps the one its entry wrote, so a further round
needs no fresh copy. -/
theorem ruleList_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (sys : System Nat Nat) (RB SC HD : Nat) (mk : WSym) (trailer : List WSym) (w : WSt)
    (hmk : mk ≠ WSym.xmark)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD) :
    ∃ (j : Nat) (w' : WSt) (cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ ruleListSetupBound (stateStore states).length (edgeStore A.edges).length
            ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length
          + ruleListBound (stateStore states).length (edgeStore A.edges).length
              ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
              (sys.rules.length * SC) RB sys.rules.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ (WSym.ssep :: mk :: trailer)))) [] [] [] [] []))
        (whlt w' (wska [] [] (edgeStore cands) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (WSym.tok Tok.s :: mk
              :: ((encListWith encRule sys.rules).map WSym.tok
                ++ WSym.ssep :: trailer)))) [] [] [] [] [])) ∧
      (∀ e, e ∈ cands ↔ ∃ r ∈ sys.rules, ∃ T ∈ Obligation.ruleSets states A r,
        e = ⟨Sum.inl r.source, r.pop, T⟩) ∧
      (∀ e ∈ cands, ∃ T, e.targets = Saturation.canon states T) := by
  obtain ⟨j1, w1, cands, hj1, h1, hmem, hcan, hsz⟩ :=
    ruleList_prefix states A sys RB SC HD mk trailer w hrule hHD
  obtain ⟨j2, w2, hj2, h2⟩ := driverFinishEnd_run states A (edgeStore cands)
    (mk :: ((encListWith encRule sys.rules).map WSym.tok ++ WSym.ssep :: trailer)) w1
    (by
      intro y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hy]
      exact hmk)
  refine ⟨j1 + j2, w2, cands, ?_, RunsTo.trans h1 h2, hmem, hcan⟩
  simp only [ruleListHaltBound] at hj2
  simp only [ruleListBound, ruleListHaltBound]
  omega

/-- **And that store is the round's candidate set**: the records the driver leaves are exactly
`Saturation.satCandidates states sys A`, member for member — the whole system's proposed edges,
with the frozen table untouched, the rule list kept and the trailer preserved.

This is one round's candidates. It is **not** a saturation step, a fixed point, or a reachability
claim. -/
theorem satCandidates_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (sys : System Nat Nat) (RB SC HD : Nat) (mk : WSym) (trailer : List WSym) (w : WSt)
    (hmk : mk ≠ WSym.xmark)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states) :
    ∃ (j : Nat) (w' : WSt) (cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ ruleListSetupBound (stateStore states).length (edgeStore A.edges).length
            ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length
          + ruleListBound (stateStore states).length (edgeStore A.edges).length
              ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
              (sys.rules.length * SC) RB sys.rules.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ (WSym.ssep :: mk :: trailer)))) [] [] [] [] []))
        (whlt w' (wska [] [] (edgeStore cands) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: (WSym.tok Tok.s :: mk
              :: ((encListWith encRule sys.rules).map WSym.tok
                ++ WSym.ssep :: trailer)))) [] [] [] [] [])) ∧
      (∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A) ∧
      (∀ e ∈ cands, ∃ T, e.targets = Saturation.canon states T) := by
  obtain ⟨j, w', cands, hj, hrun, hmem, hcan⟩ :=
    ruleList_machine states A sys RB SC HD mk trailer w hmk hrule hHD
  exact ⟨j, w', cands, hj, hrun,
    fun e => by rw [hmem, mem_satCandidates_iff states sys A hstates hroots], hcan⟩

/-- **The driver's hypothesis is the serializer's conclusion.** One rule's run is exactly what
`ruleCandidates_machine` proves, charged at `RB` and sized at `SC`; this is how a caller
discharges `ruleRuns` for every rule of a system, from the caps it already keeps. -/
theorem ruleRuns_of_fits (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW LEN LOC LS RB SC : Nat) (r : Rule Nat Nat)
    (hW : ∀ rec ∈ A.edges.map encEdge, rec.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hnd : states.Nodup) (hLOCKQ : LOC ≤ KQ)
    (hfit : ruleFits states A NT ST SS KQ WG STL ME SLM SQ K LT SW LEN LOC LS r)
    (hSC : ∀ cs : List (Edge (Nat ⊕ Nat) Nat),
      (∀ e, e ∈ cs ↔ ∃ T ∈ Obligation.ruleSets states A r,
        e = ⟨Sum.inl r.source, r.pop, T⟩) → (edgeStore cs).length ≤ SC)
    (hRB : (targetLoopBound states.length NT ST (stateStore states).length SS KQ WG
              (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
              (2 ^ states.length) K SW LEN
              (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                + (r.targets.length + 1) + LOC)
              (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                + (r.targets.length + 1))
              LOC LS (2 ^ states.length * (states.length + 1)) r.targets.length
            - targetLoopHaltBound (stateStore states).length (edgeStore A.edges).length
                (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                  + (r.targets.length + 1))
            + targetLoopDigBound (stateStore states).length (edgeStore A.edges).length
                (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                  + (r.targets.length + 1)))
          + (1 + candBound (stateStore states).length (edgeStore A.edges).length states.length
              (candPrefix r.source r.pop).length SC (2 ^ states.length)) ≤ RB) :
    ruleRuns states A RB SC r := by
  intro trailer w hne htr
  obtain ⟨j, w', cands, hj, hrun, hmem, hcap, hcan⟩ :=
    ruleCandidates_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW LEN LOC LS r
      trailer w hne htr hW hKQ hSPcap hnd hLOCKQ hfit
  have hle : (edgeStore cands).length ≤ SC := hSC cands hmem
  have hmono : candBound (stateStore states).length (edgeStore A.edges).length states.length
        (candPrefix r.source r.pop).length (edgeStore cands).length (2 ^ states.length)
      ≤ candBound (stateStore states).length (edgeStore A.edges).length states.length
          (candPrefix r.source r.pop).length SC (2 ^ states.length) := by
    simp only [candBound, candFinishBound]
    omega
  exact ⟨j, w', cands, by omega, hrun, hmem, hle, hcan⟩

/-- **What the round does with the driver's store.** Inserting the records the driver leaves into
the frozen table gives `Saturation.satStep`'s edge set, member for member — so the store is the
round's input, not merely something shaped like it.

The union loop `satStep_run` performs wants those records on the candidate stack with the table
on the store stack; the driver leaves them the other way round, with the table still framed. That
exchange — two region transfers — is the handoff, and it is **not** built here. -/
theorem driver_insertAll_satStep (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (cands : List (Edge (Nat ⊕ Nat) Nat))
    (hc : ∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A)
    (x : Edge (Nat ⊕ Nat) Nat) :
    x ∈ insertAll cands A.edges ↔ x ∈ (Saturation.satStep states sys A).edges := by
  rw [insertAll_mem, Saturation.satStep]
  show _ ↔ x ∈ Saturation.satCandidates states sys A ∪ A.edges
  rw [List.mem_union_iff, hc]

/-! ## One whole saturation round

The driver's finish is routed through a transfer into the union loop that already exists: the
candidate records go onto the candidate stack **in order**, record for record and token for token,
and the edge snapshot — frozen for the whole of candidate generation, in the frame where no rule's
run can reach it — is laid on the store stack, where it becomes the round's **mutable** table. The
declarations, the kept rule list and the trailer ride below the union loop's own stop mark, so
they survive the round. -/

/-- **The round's transfer.** From the dispatch the spent list reaches to the union loop's entry:
the consumed count's terminator dropped, the kept rule list turned around below the round's mark,
the declarations handed back, the candidate records laid above the stop mark in order, and the
frozen snapshot laid on the store stack. -/
theorem roundTransfer_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (cst cp trailer : List WSym) (w : WSt) (hcp : ∀ x ∈ cp, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ roundTransferBound (stateStore states).length (edgeStore A.edges).length
            cst.length cp.length ∧
      RunsTo wProgram j
        (wcfg .dfm w (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse
          (WSym.xmark :: (cp ++ WSym.ssep :: trailer)) [] []
          (edgeStore A.edges).reverse cst.reverse []))
        (wcfg .loop w' (wska [] [] (edgeStore A.edges) []
          (cst ++ WSym.ssep :: WSym.imark :: (stateStore states ++ WSym.ssep
            :: (cp ++ WSym.ssep :: WSym.xmark :: trailer))) [] [] [] [] [])) := by
  have h0 := step_dfm_round w
    (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse
      (WSym.xmark :: (cp ++ WSym.ssep :: trailer)) [] []
      (edgeStore A.edges).reverse cst.reverse []) (cp ++ WSym.ssep :: trailer)
    (wska_at_cand ..)
  have h1 := drain_run (src := WStk.kbk) (self := WLbl.rn0) (cont := WLbl.rn1) rfl
    [WSym.tok Tok.s] { w with sym := some WSym.xmark }
    (wska [] [WSym.tok Tok.s] [] (stateStore states).reverse
      (WSym.xmark :: (cp ++ WSym.ssep :: trailer)) [] []
      (edgeStore A.edges).reverse cst.reverse []) rfl
  simp only [wska_kbk] at h1
  have h2 := step_park (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.rn1)
    (cont := WLbl.rn2) rfl (by decide)
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] [] (stateStore states).reverse (WSym.xmark :: (cp ++ WSym.ssep :: trailer)) []
      [] (edgeStore A.edges).reverse cst.reverse []) WSym.xmark (cp ++ WSym.ssep :: trailer)
    (wska_at_cand ..)
  simp only [wska_at_pbk, wska_cand, wska_pbk] at h2
  obtain ⟨w3, h3⟩ := scanStore_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.rn2)
    (cont := WLbl.rn3) rfl (by decide) cp hcp trailer
    { sym := some WSym.xmark, eq := w.eq, hit := w.hit }
    (wska [] [] [] (stateStore states).reverse (cp ++ WSym.ssep :: trailer) [] []
      (edgeStore A.edges).reverse cst.reverse [WSym.xmark]) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h3
  obtain ⟨w4, h4⟩ := xfer_cfg (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.rn3)
    (cont := WLbl.rn4) (upd := fun w => { w with sym := none }) rfl (by decide) [WSym.xmark] w3
    (wska [] [] [] (stateStore states).reverse trailer cp.reverse []
      (edgeStore A.edges).reverse cst.reverse [WSym.xmark]) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at h4
  have h5 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.rn4) (L' := WLbl.rn5) rfl
    w4
    (wska [] [] [] (stateStore states).reverse (WSym.xmark :: trailer) cp.reverse []
      (edgeStore A.edges).reverse cst.reverse [])
  simp only [wska_at_cand, wska_cand] at h5
  obtain ⟨w6, h6⟩ := xfer_cfg (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.rn5)
    (cont := WLbl.rn6) (upd := fun w => { w with sym := none }) rfl (by decide) cp.reverse w4
    (wska [] [] [] (stateStore states).reverse (WSym.ssep :: WSym.xmark :: trailer) cp.reverse []
      (edgeStore A.edges).reverse cst.reverse []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse] at h6
  have h7 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.rn6) (L' := WLbl.rn7) rfl
    w6
    (wska [] [] [] (stateStore states).reverse
      (cp ++ WSym.ssep :: WSym.xmark :: trailer) [] [] (edgeStore A.edges).reverse cst.reverse
      [])
  simp only [wska_at_cand, wska_cand] at h7
  obtain ⟨w8, h8⟩ := xfer_cfg (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.rn7)
    (cont := WLbl.rn8) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse w6
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark :: trailer)) [] []
      (edgeStore A.edges).reverse cst.reverse []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h8
  have h9 := step_push2 (k := WStk.cand) (x := WSym.imark) (y := WSym.ssep) (L := WLbl.rn8)
    (L' := WLbl.rn9) rfl w8
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark :: trailer)) [] []
      (edgeStore A.edges).reverse cst.reverse [])
  simp only [wska_at_cand, wska_cand] at h9
  obtain ⟨w10, h10⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.cand) (self := WLbl.rn9)
    (cont := WLbl.rn10) (upd := fun w => { w with sym := none }) rfl (by decide) cst.reverse w8
    (wska [] [] [] []
      (WSym.ssep :: WSym.imark :: (stateStore states ++ WSym.ssep
        :: (cp ++ WSym.ssep :: WSym.xmark :: trailer))) [] []
      (edgeStore A.edges).reverse cst.reverse []) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse] at h10
  obtain ⟨w11, h11⟩ := xfer_cfg (src := WStk.obk) (dst := WStk.str) (self := WLbl.rn10)
    (cont := WLbl.loop) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse w10
    (wska [] [] [] []
      (cst ++ WSym.ssep :: WSym.imark :: (stateStore states ++ WSym.ssep
        :: (cp ++ WSym.ssep :: WSym.xmark :: trailer))) [] []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_str, wska_obk, wska_str, List.reverse_reverse, List.append_nil] at h11
  have c1 := RunsTo.trans (RunsTo.one h0) (RunsTo.trans h1 (RunsTo.one h2))
  have c2 := RunsTo.trans c1 (RunsTo.trans h3 h4)
  have c3 := RunsTo.trans c2 (RunsTo.trans (RunsTo.one h5) h6)
  have c4 := RunsTo.trans c3 (RunsTo.trans (RunsTo.one h7) h8)
  have c5 := RunsTo.trans c4 (RunsTo.trans (RunsTo.one h9) (RunsTo.trans h10 h11))
  refine ⟨_, _, ?_, c5⟩
  have hsm : ((stateStore states).reverse).length = (stateStore states).length :=
    List.length_reverse ..
  have hsl : ((edgeStore A.edges).reverse).length = (edgeStore A.edges).length :=
    List.length_reverse ..
  have hcst : cst.reverse.length = cst.length := List.length_reverse ..
  have hcpl : cp.reverse.length = cp.length := List.length_reverse ..
  have h1s : ([WSym.tok Tok.s] : List WSym).length = 1 := rfl
  have hxm : ([WSym.xmark] : List WSym).length = 1 := rfl
  simp only [roundTransferBound]
  omega

/-- **The union loop, with everything below the stop mark preserved**: `union_edges` with a
trailer, which is what a round needs — the declarations, the kept rule list and the caller's own
trailer ride below the mark and come back in the frame. -/
theorem union_edges_tail (W : Nat) (cs es : List (Edge (Nat ⊕ Nat) Nat)) (rest : List WSym)
    (w : WSt) (hes : ∀ x ∈ es, (encEdge x).length ≤ W)
    (hcs : ∀ x ∈ cs, (encEdge x).length ≤ W) :
    ∃ (j : Nat) (w' : WSt), j ≤ unionBound W es.length cs.length ∧
      RunsTo wProgram j
        (wcfg .loop w (wsk [] [] (edgeStore es) [] (edgeStore cs ++ WSym.ssep :: rest) []))
        (wcfg .over w' (wsk [] [] (edgeStore (insertAll cs es)) [] rest [])) := by
  obtain ⟨j, w', hj, hrun⟩ := union_run W (StopMark.mark rest) (cs.map encEdge)
    (es.map encEdge) [] w
    (by
      intro r hr
      obtain ⟨x, hx, hxr⟩ := List.mem_map.1 hr
      rw [← hxr]
      exact hes x hx)
    (by
      intro r hr
      obtain ⟨x, hx, hxr⟩ := List.mem_map.1 hr
      rw [← hxr]
      exact hcs x hx)
    (by simp)
  rw [List.length_map, List.length_map] at hj
  rw [insertAllRec_map] at hrun
  exact ⟨j, w', hj, hrun⟩

/-- **One whole saturation round, on one machine.** The input is the declaration records, the
encoded **edge snapshot**, and the canonically encoded counted rule list with the round's mark at
the head of what follows it. The driver generates the round's candidates against that snapshot —
frozen for the whole of generation — the transfer lays them on the candidate stack in order and
the snapshot on the store stack, and the union loop inserts them one record at a time.

What the run ends with is a **duplicate-free** edge store denoting exactly
`Saturation.satStep states sys A`, member for member, with the declarations, the rule list (still
canonically encoded) and the trailer in the frame — the shape the next round's entry reads, one
region transfer away. -/
theorem satRound_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (sys : System Nat Nat) (RB SC HD W : Nat) (trailer : List WSym) (w : WSt)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD)
    (hes : ∀ x ∈ A.edges, (encEdge x).length ≤ W)
    (hcs : ∀ r ∈ sys.rules, ∀ T ∈ Obligation.ruleSets states A r,
      (encEdge ⟨Sum.inl r.source, r.pop, T⟩).length ≤ W)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states) :
    ∃ (j : Nat) (w' : WSt) (es cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ satRoundBound (stateStore states).length (edgeStore A.edges).length
            ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
            (sys.rules.length * SC) RB sys.rules.length
            ((encListWith encRule sys.rules).map WSym.tok).length W A.edges.length
            cands.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ (WSym.ssep :: WSym.xmark :: trailer)))) [] [] [] [] []))
        (wcfg .over w' (wsk [] [] (edgeStore es) []
          (WSym.imark :: (stateStore states ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ WSym.ssep :: WSym.xmark :: trailer))) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys A).edges) ∧
      (A.edges.Nodup → es.Nodup) ∧
      (∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A) ∧
      es = insertAll cands A.edges := by
  obtain ⟨j1, w1, cands, hj1, h1, hmem, hcan, hsz⟩ :=
    ruleList_prefix states A sys RB SC HD WSym.xmark trailer w hrule hHD
  have hmemsat : ∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A :=
    fun e => by rw [hmem, mem_satCandidates_iff states sys A hstates hroots]
  obtain ⟨j2, w2, hj2, h2⟩ := roundTransfer_run states A (edgeStore cands)
    ((encListWith encRule sys.rules).map WSym.tok) trailer w1
    (map_tok_ne_mark _ WSym.ssep (by intro t hc; exact absurd hc (by simp)))
  obtain ⟨j3, w3, hj3, h3⟩ := union_edges_tail W cands A.edges
    (WSym.imark :: (stateStore states ++ WSym.ssep
      :: ((encListWith encRule sys.rules).map WSym.tok
        ++ WSym.ssep :: WSym.xmark :: trailer))) w2 hes
    (by
      intro x hx
      obtain ⟨r, hr, T, hT, hxe⟩ := hmem x |>.1 hx
      rw [hxe]
      exact hcs r hr T hT)
  refine ⟨j1 + (j2 + j3), w3, insertAll cands A.edges, cands, ?_, ?_, ?_, ?_, hmemsat, rfl⟩
  · have hmono : roundTransferBound (stateStore states).length (edgeStore A.edges).length
          (edgeStore cands).length ((encListWith encRule sys.rules).map WSym.tok).length
        ≤ roundTransferBound (stateStore states).length (edgeStore A.edges).length
            (sys.rules.length * SC) ((encListWith encRule sys.rules).map WSym.tok).length := by
      simp only [roundTransferBound]
      omega
    simp only [satRoundBound]
    omega
  · refine RunsTo.trans h1 (RunsTo.trans h2 ?_)
    simpa only [wsk] using h3
  · intro x
    rw [driver_insertAll_satStep states sys A cands hmemsat x]
  · intro h
    exact insertAll_nodup _ h

end Silmaril.Proofs.Computability.Pds.Store

end
