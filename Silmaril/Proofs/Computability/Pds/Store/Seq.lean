module

public import Silmaril.Proofs.Computability.Pds.Store.Slot

/-!
# The whole one-letter mask sequence, driven over the declaration records

[The slot builder](Slot.lean) produces **one** declaration's slot of edge masks from the frozen
edge store. This module drives it over the declaration records themselves: the driver takes the
next record off the frame, builds that declaration's head at runtime from the record and a
reusable copy of the encoded letter, runs the slot builder with its own **exit mark**, files the
slot it comes back with, and goes on to the next record — emitting one slot per declaration, in
declaration order, including the empty slots of declarations with no outgoing edge.

Nothing is dispatched from Lean: the heads are not a Lean-built list, the slots are not Lean
masks, and the loop is the machine's own. The frozen table, the declaration records, the letter,
the records still to come and the sequence being built all ride in a protected frame on the
candidate stack, because the slot run frames every other stack.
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

/-! ## The driver's own dispatches -/

/-- The look that asks whether a slot is waiting to be filed: nothing on the stack the slot
run's exit marks, so this is the first declaration. -/
theorem step_popd_nil {src : WStk} {L La Lb : WLbl}
    (hL : wProgram L = TM2.Stmt.pop src (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => La) (TM2.Stmt.goto fun _ => Lb)))
    (w : WSt) (s : WStk → List WSym) (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg La { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- And with the mark there, the slot is filed: the mark is spent reading it. -/
theorem step_popd_cons {src : WStk} {L La Lb : WLbl}
    (hL : wProgram L = TM2.Stmt.pop src (fun w v => { w with sym := v })
      (TM2.Stmt.branch (fun w => w.sym.isNone)
        (TM2.Stmt.goto fun _ => La) (TM2.Stmt.goto fun _ => Lb)))
    (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg Lb { w with sym := some x } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  rfl

/-- The look the finished sequence is read at: nothing below it in the frame, so the sequence is
all that was asked for. -/
theorem step_rx_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .rx w s) = some (wcfg .r6 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .rx) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- The same look with the producer's exit mark below the sequence: the layer run is to read what
was produced, and the mark is spent. -/
theorem step_rx_lmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.lmark :: xs) :
    TM2.step wProgram (wcfg .rx w s)
      = some (wcfg .v0 { w with sym := some WSym.lmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .rx) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- The same look with the **word driver's** mark: the sequence is handed off as well, and the
mark that says the layer run is to come back to the word driver is written where the handoff
reads it. -/
theorem step_rx_wmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.wmark :: xs) :
    TM2.step wProgram (wcfg .rx w s)
      = some (wcfg .v0 { w with sym := some WSym.wmark }
          (Function.update (Function.update s .cand xs) .npre (WSym.wmark :: s .npre))) := by
  show some (TM2.stepAux (wProgram .rx) w s) = _
  have hb : ((some WSym.wmark == some WSym.lmark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rw [Function.update_of_ne (by decide : WStk.npre ≠ WStk.cand)]
  rfl

/-- And with anything else there, the frame is put back exactly and the sequence is kept. -/
theorem step_rx_other (w : WSt) (s : WStk → List WSym) (x : WSym) (hx : x ≠ WSym.lmark)
    (hx2 : x ≠ WSym.wmark) (xs : List WSym) (h : s .cand = x :: xs) :
    TM2.step wProgram (wcfg .rx w s) = some (wcfg .r6 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .rx) w s) = _
  have hb : ((some x == some WSym.lmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  have hb2 : ((some x == some WSym.wmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx2
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, hb2,
    Option.isNone_some, Bool.cond_false, Option.getD_some, Function.update_idem,
    Function.update_self]
  rw [← h, upd_id]
  rfl

/-- The halt the driver's last label is. -/
theorem step_hlt {L : WLbl} (hL : wProgram L = TM2.Stmt.halt) (w : WSt)
    (s : WStk → List WSym) : TM2.step wProgram (wcfg L w s) = some (whlt w s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux]
  rfl

/-- Two marks written in one transition: a filed slot's store mark and the driver's own. -/
theorem step_push2 {k : WStk} {x y : WSym} {L L' : WLbl}
    (hL : wProgram L = TM2.Stmt.push k (fun _ => x)
      (TM2.Stmt.push k (fun _ => y) (TM2.Stmt.goto fun _ => L')))
    (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg L' w (Function.update s k (y :: x :: s k))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux, Function.update_self, Function.update_idem]
  rfl

/-- The handoff's own look: nothing parked, so the delimiter it leaves below the spent layer is
the plain sequence mark and the layer run will halt. -/
theorem step_v4_nil (w : WSt) (s : WStk → List WSym) (h : s .npre = []) :
    TM2.step wProgram (wcfg .v4 w s)
      = some (wcfg .v5 { w with sym := none }
          (Function.update s .cand (WSym.esep :: WSym.esep :: WSym.esep :: s .cand))) := by
  show some (TM2.stepAux (wProgram .v4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil, Function.update_self,
    Function.update_idem]
  rw [Function.update_of_ne (by decide : WStk.cand ≠ WStk.npre), upd_self h]
  rfl

/-- And with the word driver's mark parked, the delimiter is that mark: the layer run's own look
will find it and run the next letter. -/
theorem step_v4_wmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .npre = WSym.wmark :: xs) :
    TM2.step wProgram (wcfg .v4 w s)
      = some (wcfg .v5 { w with sym := some WSym.wmark }
          (Function.update (Function.update s .npre xs) .cand
            (WSym.esep :: WSym.esep :: WSym.wmark :: s .cand))) := by
  show some (TM2.stepAux (wProgram .v4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Function.update_self, Function.update_idem]
  rw [Function.update_of_ne (by decide : WStk.cand ≠ WStk.npre)]
  rfl

/-- Three marks written in one transition: the two the layer run reads below its input, and the
one that tells the spent layer from the frame below it. -/
theorem step_push3 {k : WStk} {x y z : WSym} {L L' : WLbl}
    (hL : wProgram L = TM2.Stmt.push k (fun _ => x)
      (TM2.Stmt.push k (fun _ => y)
        (TM2.Stmt.push k (fun _ => z) (TM2.Stmt.goto fun _ => L'))))
    (w : WSt) (s : WStk → List WSym) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg L' w (Function.update s k (z :: y :: x :: s k))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL]
  simp only [TM2.stepAux, Function.update_self, Function.update_idem]
  rfl

/-! ## The bound a declaration's slot is charged at

The slot run's own bound is in the head it was given and the tails it matched, which differ from
declaration to declaration; the driver charges every declaration at the largest. -/

theorem slotBound_mono {W NT ST SM SS KQ WG N SL STL STL' M M' K K' : Nat}
    (hS : STL ≤ STL') (hM : M ≤ M') (hK : K ≤ K') :
    slotBound W NT ST SM SS KQ WG N SL STL M K
      ≤ slotBound W NT ST SM SS KQ WG N SL STL' M' K' := by
  have h1 : N * genStep WG K 0 ≤ N * genStep WG K' 0 :=
    Nat.mul_le_mul_left _ (by simp only [genStep]; omega)
  have h2 : M * slotStepBound W NT ST SM SS KQ ≤ M' * slotStepBound W NT ST SM SS KQ :=
    Nat.mul_le_mul_right _ hM
  have h3 : M * (W + 2) ≤ M' * (W + 2) := Nat.mul_le_mul_right _ hM
  simp only [slotBound, genBound]
  omega

/-! ## The frame dismantled, and the next head assembled

One pass per part of the frame, in order: the declaration records and the table are parked, the
next declaration record is taken, the records still to come are parked, and the letter is
duplicated — one copy to build this head with, one to put back. -/

theorem seqTake_run (sms tbl iter letter acc sl om : List WSym) (q : List Tok)
    (hsm : ∀ x ∈ sms, x ≠ WSym.ssep) (htb : ∀ x ∈ tbl, x ≠ WSym.esep)
    (hit : ∀ x ∈ iter, x ≠ WSym.ssep) (hlt : ∀ x ∈ letter, x ≠ WSym.ssep)
    (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (sms.length + tbl.length + q.length + iter.length + letter.length + 5)
        (wcfg .p0 w (wska [] [] sl []
          (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: (q.map WSym.tok ++ WSym.sep :: iter
            ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)))) [] om [] [] []))
        (wcfg .p5 w' (wska [] tbl.reverse sl sms.reverse acc letter.reverse om
          (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse)) := by
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.p0)
    (cont := WLbl.p1) rfl (by decide) sms hsm
    (tbl ++ WSym.esep :: (q.map WSym.tok ++ WSym.sep :: iter
      ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))) w
    (wska [] [] sl []
      (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: (q.map WSym.tok ++ WSym.sep :: iter
        ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)))) [] om [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.p1)
    (cont := WLbl.p2) rfl (by decide) tbl htb
    (q.map WSym.tok ++ WSym.sep :: iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)) w1
    (wska [] [] sl sms.reverse
      (tbl ++ WSym.esep :: (q.map WSym.tok ++ WSym.sep :: iter
        ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))) [] om [] [] []) rfl
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h2
  obtain ⟨w3, h3⟩ := scanRecS_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.p2)
    (cont := WLbl.p3) (done := WLbl.r0) rfl (by decide) q
    (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)) w2
    (wska [] tbl.reverse sl sms.reverse
      (q.map WSym.tok ++ WSym.sep :: iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)) []
      om [] [] []) (by rw [wska_at_cand, List.append_assoc, List.cons_append])
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h3
  obtain ⟨w4, h4⟩ := scanStore_run (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.p3)
    (cont := WLbl.p4) rfl (by decide) iter hit (letter ++ WSym.ssep :: acc) w3
    (wska [] tbl.reverse sl sms.reverse (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)) []
      om (q.map WSym.tok).reverse [] []) rfl
  simp only [wska_at_pbk, wska_cand, wska_pbk, List.append_nil] at h4
  obtain ⟨w5, h5⟩ := scanStore2_run (src := WStk.cand) (d1 := WStk.obk) (d2 := WStk.cbk)
    (self := WLbl.p4) (cont := WLbl.p5) rfl (by decide) (by decide) (by decide) letter hlt
    acc w4
    (wska [] tbl.reverse sl sms.reverse (letter ++ WSym.ssep :: acc) [] om
      (q.map WSym.tok).reverse [] iter.reverse) rfl
  simp only [wska_at_obk, wska_at_cbk, wska_cand, wska_obk, wska_cbk, List.append_nil] at h5
  refine ⟨w5, ?_⟩
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans h1 h2) h3) h4) h5
  have hcount : sms.length + 1 + (tbl.length + 1) + (q.length + 1) + (iter.length + 1)
        + (letter.length + 1)
      = sms.length + tbl.length + q.length + iter.length + letter.length + 5 := by omega
  rw [← hcount]
  exact hchain

/-! ## The next head, and the slot run entered

The frame is rebuilt innermost part first, the table goes back on the store stack, the head goes
on the key stack — the declaration record and the letter, in that order, which is exactly
`edgeHead` — and the driver's own mark is written where the slot run's exit reads it. -/

theorem seqBuild_run (sms tbl iter letter acc : List WSym) (q : List Tok) (w : WSt) :
    RunsTo wProgram
        (sms.length + tbl.length + iter.length + 2 * letter.length + q.length + 11)
        (wcfg .p8 w (wska [] tbl.reverse [] sms.reverse acc letter.reverse []
          (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse))
        (wcfg .gcmp wStart (wska (q.map WSym.tok ++ letter) [] tbl []
          (WSym.gmark :: (sms ++ WSym.ssep :: (WSym.esep :: (iter
            ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))))) [WSym.smark] [] [] [] [])) := by
  have h1 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.p8) (L' := WLbl.p9) rfl w
    (wska [] tbl.reverse [] sms.reverse acc letter.reverse []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse)
  simp only [wska_at_cand, wska_cand] at h1
  have h2 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.p9)
    (cont := WLbl.p10) (upd := fun w => { w with sym := none }) rfl (by decide)
    letter.reverse w
    (wska [] tbl.reverse [] sms.reverse (WSym.ssep :: acc) letter.reverse []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h2
  have h3 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.p10) (L' := WLbl.p11) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] tbl.reverse [] sms.reverse (letter ++ WSym.ssep :: acc) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse)
  simp only [wska_at_cand, wska_cand] at h3
  have h4 := xfer_run (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.p11)
    (cont := WLbl.p12) (upd := fun w => { w with sym := none }) rfl (by decide)
    iter.reverse { sym := none, eq := w.eq, hit := w.hit }
    (wska [] tbl.reverse [] sms.reverse (WSym.ssep :: (letter ++ WSym.ssep :: acc)) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] iter.reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h4
  have h5 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.p12) (L' := WLbl.p13) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] tbl.reverse [] sms.reverse (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))
      [] [] (letter.reverse ++ (q.map WSym.tok).reverse) [] [])
  simp only [wska_at_cand, wska_cand] at h5
  have h6 := xfer_run (src := WStk.kbk) (dst := WStk.str) (self := WLbl.p13)
    (cont := WLbl.p14) (upd := fun w => { w with sym := none }) rfl (by decide)
    tbl.reverse { sym := none, eq := w.eq, hit := w.hit }
    (wska [] tbl.reverse [] sms.reverse
      (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] []) rfl
  simp only [wska_at_str, wska_kbk, wska_str, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h6
  have h7 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.p14) (L' := WLbl.p15) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl sms.reverse
      (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] [])
  simp only [wska_at_cand, wska_cand] at h7
  have h8 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.p15)
    (cont := WLbl.p16) (upd := fun w => { w with sym := none }) rfl (by decide)
    sms.reverse { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl sms.reverse
      (WSym.ssep :: (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc)))) [] []
      (letter.reverse ++ (q.map WSym.tok).reverse) [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h8
  have h9 := step_pushc (k := WStk.cand) (x := WSym.gmark) (L := WLbl.p16) (L' := WLbl.p17) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl []
      (sms ++ WSym.ssep :: (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep :: acc))))
      [] [] (letter.reverse ++ (q.map WSym.tok).reverse) [] [])
  simp only [wska_at_cand, wska_cand] at h9
  have h10 := xfer_run (src := WStk.obk) (dst := WStk.key) (self := WLbl.p17)
    (cont := WLbl.p18) (upd := fun _ => ({ sym := none, eq := true, hit := false } : WSt)) rfl
    (by decide) (letter.reverse ++ (q.map WSym.tok).reverse)
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl []
      (WSym.gmark
        :: (sms ++ WSym.ssep :: (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep
          :: acc))))) [] [] (letter.reverse ++ (q.map WSym.tok).reverse) [] []) rfl
  simp only [wska_at_key, wska_obk, wska_key, List.append_nil, List.length_append,
    List.length_reverse, List.length_map] at h10
  rw [show (letter.reverse ++ (q.map WSym.tok).reverse).reverse = q.map WSym.tok ++ letter from
    by rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse]] at h10
  have h11 := step_pushc (k := WStk.cbk) (x := WSym.smark) (L := WLbl.p18) (L' := WLbl.gcmp)
    rfl ({ sym := none, eq := true, hit := false } : WSt)
    (wska (q.map WSym.tok ++ letter) [] tbl []
      (WSym.gmark
        :: (sms ++ WSym.ssep :: (WSym.esep :: (iter ++ WSym.ssep :: (letter ++ WSym.ssep
          :: acc))))) [] [] [] [] [])
  simp only [wska_at_cbk, wska_cbk] at h11
  have c1 := RunsTo.trans (RunsTo.one h1) h2
  have c2 := RunsTo.trans c1 (RunsTo.one h3)
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 (RunsTo.one h5)
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 (RunsTo.one h7)
  have c7 := RunsTo.trans c6 h8
  have c8 := RunsTo.trans c7 (RunsTo.one h9)
  have c9 := RunsTo.trans c8 h10
  have hchain := RunsTo.trans c9 (RunsTo.one h11)
  have hcount : 1 + (letter.length + 1) + 1 + (iter.length + 1) + 1 + (tbl.length + 1) + 1
        + (sms.length + 1) + 1 + (letter.length + q.length + 1) + 1
      = sms.length + tbl.length + iter.length + 2 * letter.length + q.length + 11 := by omega
  rw [← hcount, wStart]
  exact hchain

/-! ## One declaration, from the driver's look to the driver's look

The frame is dismantled, the slot the last run produced is filed, this declaration's head is
assembled and the slot builder is run with the driver's exit mark — which brings the machine
back to the driver's own first label, with the new slot on the store stack and the records still
to come where the next look reads them. -/

theorem seqIter_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (W KQ NT ST SS : Nat) (q : Nat ⊕ Nat) (qs : List (Nat ⊕ Nat))
    (acc accOut sl om tail : List WSym) (w : WSt)
    (hom : (om = [] ∧ sl = [] ∧ accOut = acc)
      ∨ (om = [WSym.smark] ∧ accOut = WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc)))
    (hK : (edgeHead q γ).length ≤ W)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ W)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hsz : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
      ∧ (encListWith encState e.targets).length ≤ ST ∧ (stateStore e.targets).length ≤ SS) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ slotBound states.length NT ST (stateStore states).length SS KQ W
            (A.edges.map encEdge).length (edgeStore A.edges).length
            (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length
            (Obligation.edgesFrom A q γ).length (edgeHead q γ).length
          + (2 * (stateStore states).length + 2 * (edgeStore A.edges).length
            + 2 * (stateStore qs).length + 3 * (encNat γ).length + 2 * (encState q).length
            + sl.length + 19) ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] sl []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore (q :: qs) ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: tail))))) [] om
          [] [] []))
        (wcfg .p0 w' (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore qs ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: (accOut ++ WSym.esep :: tail))))) []
          [WSym.smark] [] [] [])) := by
  have hfr : ∀ (Y : List WSym), stateStore (q :: qs) ++ WSym.ssep :: Y
      = (encState q).map WSym.tok ++ WSym.sep :: stateStore qs ++ WSym.ssep :: Y := by
    intro Y
    rw [stateStore_cons]
  rw [hfr]
  have hlt : ∀ x ∈ keySyms (encNat γ), x ≠ WSym.ssep := by
    intro x hx
    obtain ⟨t, _, ht⟩ := List.mem_map.1 hx
    rw [← ht]
    exact fun hc => by simp at hc
  -- the frame, dismantled
  obtain ⟨w1, h1⟩ := seqTake_run (stateStore states) (edgeStore A.edges) (stateStore qs)
    (keySyms (encNat γ)) (acc ++ WSym.esep :: tail) sl om (encState q)
    (storeSyms_no_ssep _) (storeSyms_no_esep _) (storeSyms_no_ssep _) hlt w
  -- the slot the last run produced, filed
  obtain ⟨jm, wm, hjm, hm⟩ : ∃ (jm : Nat) (wm : WSt), jm ≤ sl.length + 3 ∧ RunsTo wProgram jm
      (wcfg .p5 w1 (wska [] (edgeStore A.edges).reverse sl (stateStore states).reverse
        (acc ++ WSym.esep :: tail) (keySyms (encNat γ)).reverse om
        ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
        (stateStore qs).reverse))
      (wcfg .p8 wm (wska [] (edgeStore A.edges).reverse [] (stateStore states).reverse
        (accOut ++ WSym.esep :: tail) (keySyms (encNat γ)).reverse []
        ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
        (stateStore qs).reverse)) := by
    rcases hom with ⟨ho, hs, ha⟩ | ⟨ho, ha⟩
    · subst ho
      subst hs
      subst ha
      exact ⟨1, _, by omega, RunsTo.one (step_popd_nil (L := WLbl.p5) (La := WLbl.p8)
        (Lb := WLbl.p6) rfl w1 _ rfl)⟩
    · subst ho
      subst ha
      have g1 := step_popd_cons (L := WLbl.p5) (La := WLbl.p8) (Lb := WLbl.p6) rfl w1
        (wska [] (edgeStore A.edges).reverse sl (stateStore states).reverse
          (acc ++ WSym.esep :: tail) (keySyms (encNat γ)).reverse [WSym.smark]
          ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
          (stateStore qs).reverse) WSym.smark [] rfl
      rw [wska_out] at g1
      have g2 := xfer_run (src := WStk.str) (dst := WStk.cand) (self := WLbl.p6)
        (cont := WLbl.p7) (upd := fun w => { w with sym := none }) rfl (by decide) sl
        { w1 with sym := some WSym.smark }
        (wska [] (edgeStore A.edges).reverse sl (stateStore states).reverse
          (acc ++ WSym.esep :: tail) (keySyms (encNat γ)).reverse []
          ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
          (stateStore qs).reverse) rfl
      simp only [wska_at_cand, wska_str, wska_cand] at g2
      have g3 := step_push2 (k := WStk.cand) (x := WSym.ssep) (y := WSym.dmark)
        (L := WLbl.p7) (L' := WLbl.p8) rfl { sym := none, eq := w1.eq, hit := w1.hit }
        (wska [] (edgeStore A.edges).reverse [] (stateStore states).reverse
          (sl.reverse ++ (acc ++ WSym.esep :: tail)) (keySyms (encNat γ)).reverse []
          ((keySyms (encNat γ)).reverse ++ ((encState q).map WSym.tok).reverse) []
          (stateStore qs).reverse)
      simp only [wska_at_cand, wska_cand] at g3
      rw [show WSym.dmark :: WSym.ssep :: (sl.reverse ++ (acc ++ WSym.esep :: tail))
          = (WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc)) ++ WSym.esep :: tail from by
        rw [List.cons_append, List.cons_append, List.append_assoc]] at g3
      have gchain := RunsTo.trans (RunsTo.trans (RunsTo.one g1) g2) (RunsTo.one g3)
      exact ⟨_, _, by omega, gchain⟩
  -- the next head, assembled, and the slot builder entered
  have h2 := seqBuild_run (stateStore states) (edgeStore A.edges) (stateStore qs)
    (keySyms (encNat γ)) (accOut ++ WSym.esep :: tail) (encState q) wm
  rw [show (encState q).map WSym.tok ++ keySyms (encNat γ) = keySyms (edgeHead q γ) from by
    rw [edgeHead, keySyms, keySyms, List.map_append]] at h2
  -- that declaration's slot, with the driver's mark below the accumulator
  obtain ⟨j3, w3, hj3, h3⟩ := slot_cont states A q γ W KQ NT ST SS
    (WSym.esep :: (stateStore qs ++ WSym.ssep
      :: (keySyms (encNat γ) ++ WSym.ssep :: (accOut ++ WSym.esep :: tail))))
    [WSym.smark] (by simp) hK hW hKQ hsz
  have h4 := step_e6_smark w3
    (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
        :: (stateStore qs ++ WSym.ssep
          :: (keySyms (encNat γ) ++ WSym.ssep :: (accOut ++ WSym.esep :: tail)))))
      [WSym.smark] [] [] [] []) [] rfl
  simp only [wska_at_out, wska_cbk, wska_out] at h4
  have c1 := RunsTo.trans h1 hm
  have c2 := RunsTo.trans c1 h2
  have c3 := RunsTo.trans c2 h3
  have hchain := RunsTo.trans c3 (RunsTo.one h4)
  refine ⟨_, _, ?_, hchain⟩
  rw [keySyms_length] at *
  omega

/-! ## The declarations spent

The letter is dropped, the last slot filed, and the accumulated sequence laid on the store stack
in **declaration order** — one pass, which reverses the newest-first accumulator. The frozen
table and the declaration records go back in the frame. -/

theorem seqFinish_run (sms tbl letter acc accOut rest sl om : List WSym) (w : WSt)
    (hlt : ∀ x ∈ letter, x ≠ WSym.ssep) (hao : ∀ x ∈ accOut, x ≠ WSym.esep)
    (hom : (om = [] ∧ sl = [] ∧ accOut = acc)
      ∨ (om = [WSym.smark] ∧ accOut = WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc))) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ 2 * letter.length + accOut.length + sl.length + 6 ∧
      RunsTo wProgram j
        (wcfg .r0 w (wska [] tbl.reverse sl sms.reverse
          (letter ++ WSym.ssep :: (acc ++ WSym.esep :: rest)) [] om [] [] []))
        (wcfg .rx w' (wska [] tbl.reverse accOut.reverse sms.reverse rest [] [] [] [] [])) := by
  -- the letter, aside
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.r0)
    (cont := WLbl.r1) rfl (by decide) letter hlt (acc ++ WSym.esep :: rest) w
    (wska [] tbl.reverse sl sms.reverse (letter ++ WSym.ssep :: (acc ++ WSym.esep :: rest)) []
      om [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  -- the last slot, filed
  obtain ⟨jm, wm, hjm, hm⟩ : ∃ (jm : Nat) (wm : WSt), jm ≤ sl.length + 3 ∧ RunsTo wProgram jm
      (wcfg .r1 w1 (wska [] tbl.reverse sl sms.reverse (acc ++ WSym.esep :: rest) [] om
        letter.reverse [] []))
      (wcfg .r4 wm (wska [] tbl.reverse [] sms.reverse (accOut ++ WSym.esep :: rest) [] []
        letter.reverse [] [])) := by
    rcases hom with ⟨ho, hs, ha⟩ | ⟨ho, ha⟩
    · subst ho
      subst hs
      subst ha
      exact ⟨1, _, by omega, RunsTo.one (step_popd_nil (L := WLbl.r1) (La := WLbl.r4)
        (Lb := WLbl.r2) rfl w1 _ rfl)⟩
    · subst ho
      subst ha
      have g1 := step_popd_cons (L := WLbl.r1) (La := WLbl.r4) (Lb := WLbl.r2) rfl w1
        (wska [] tbl.reverse sl sms.reverse (acc ++ WSym.esep :: rest) [] [WSym.smark]
          letter.reverse [] []) WSym.smark [] rfl
      rw [wska_out] at g1
      have g2 := xfer_run (src := WStk.str) (dst := WStk.cand) (self := WLbl.r2)
        (cont := WLbl.r3) (upd := fun w => { w with sym := none }) rfl (by decide) sl
        { w1 with sym := some WSym.smark }
        (wska [] tbl.reverse sl sms.reverse (acc ++ WSym.esep :: rest) [] []
          letter.reverse [] []) rfl
      simp only [wska_at_cand, wska_str, wska_cand] at g2
      have g3 := step_push2 (k := WStk.cand) (x := WSym.ssep) (y := WSym.dmark)
        (L := WLbl.r3) (L' := WLbl.r4) rfl { sym := none, eq := w1.eq, hit := w1.hit }
        (wska [] tbl.reverse [] sms.reverse (sl.reverse ++ (acc ++ WSym.esep :: rest)) [] []
          letter.reverse [] [])
      simp only [wska_at_cand, wska_cand] at g3
      rw [show WSym.dmark :: WSym.ssep :: (sl.reverse ++ (acc ++ WSym.esep :: rest))
          = (WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc)) ++ WSym.esep :: rest from by
        rw [List.cons_append, List.cons_append, List.append_assoc]] at g3
      have gchain := RunsTo.trans (RunsTo.trans (RunsTo.one g1) g2) (RunsTo.one g3)
      exact ⟨_, _, by omega, gchain⟩
  -- the sequence, in order, on the store stack
  obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.str) (self := WLbl.r4)
    (cont := WLbl.r5) rfl (by decide) accOut hao rest wm
    (wska [] tbl.reverse [] sms.reverse (accOut ++ WSym.esep :: rest) [] [] letter.reverse
      [] []) rfl
  simp only [wska_at_str, wska_cand, wska_str, List.append_nil] at h2
  -- the letter, dropped
  have h3 := drain_run (src := WStk.obk) (self := WLbl.r5) (cont := WLbl.rx) rfl
    letter.reverse w2
    (wska [] tbl.reverse accOut.reverse sms.reverse rest [] [] letter.reverse [] []) rfl
  simp only [wska_obk, List.length_reverse] at h3
  have c1 := RunsTo.trans h1 hm
  have c2 := RunsTo.trans c1 h2
  have hchain := RunsTo.trans c2 h3
  exact ⟨_, _, by omega, hchain⟩

/-! ## The two exits

The look at `.rx` reads what the frame says is wanted: with nothing below the sequence the
machine hands the table and the declaration records back and halts, and with the producer's
exit mark there the sequence is handed to the layer run in the same machine. -/

/-- The halting exit: the frozen table and the declaration records back in the frame. -/
theorem seqHalt_run (sms tbl rest seq : List WSym) (w : WSt)
    (hrest : ∀ x ∈ rest.head?, x ≠ WSym.lmark ∧ x ≠ WSym.wmark) :
    ∃ (j : Nat) (w' : WSt), j ≤ sms.length + tbl.length + 5 ∧
      RunsTo wProgram j
        (wcfg .rx w (wska [] tbl.reverse seq sms.reverse rest [] [] [] [] []))
        (whlt w' (wska [] [] seq [] (sms ++ WSym.ssep :: (tbl ++ rest))
          [] [] [] [] [])) := by
  -- the look: nothing the frame wants done with the sequence
  obtain ⟨w0, h0⟩ : ∃ (w0 : WSt), RunsTo wProgram 1
      (wcfg .rx w (wska [] tbl.reverse seq sms.reverse rest [] [] [] [] []))
      (wcfg .r6 w0 (wska [] tbl.reverse seq sms.reverse rest [] [] [] [] [])) := by
    cases rest with
    | nil =>
      exact ⟨_, RunsTo.one (step_rx_nil w
        (wska [] tbl.reverse seq sms.reverse [] [] [] [] [] []) rfl)⟩
    | cons x xs =>
      exact ⟨_, RunsTo.one (step_rx_other w
        (wska [] tbl.reverse seq sms.reverse (x :: xs) [] [] [] [] []) x
        (hrest x (by simp)).1 (hrest x (by simp)).2 xs rfl)⟩
  have h4 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.r6)
    (cont := WLbl.r7) (upd := fun w => { w with sym := none }) rfl (by decide) tbl.reverse w0
    (wska [] tbl.reverse seq sms.reverse rest [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h4
  have h5 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.r7) (L' := WLbl.r8) rfl
    { sym := none, eq := w0.eq, hit := w0.hit }
    (wska [] [] seq sms.reverse (tbl ++ rest) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h5
  have h6 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.r8)
    (cont := WLbl.r9) (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := w0.eq, hit := w0.hit }
    (wska [] [] seq sms.reverse (WSym.ssep :: (tbl ++ rest)) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h6
  have h7 := step_hlt (L := WLbl.r9) rfl { sym := none, eq := w0.eq, hit := w0.hit }
    (wska [] [] seq [] (sms ++ WSym.ssep :: (tbl ++ rest)) [] [] [] [] [])
  have c1 := RunsTo.trans h0 h4
  have c2 := RunsTo.trans c1 (RunsTo.one h5)
  have c3 := RunsTo.trans c2 h6
  have hchain := RunsTo.trans c3 (RunsTo.one h7)
  exact ⟨_, _, by omega, hchain⟩

/-- **The handoff**: the frozen previous layer is taken off the frame, the table and the
declaration records go below the two sequence marks the layer run reads, the sequence is moved
across in **two** passes — which is what preserves its order — and the previous layer is laid on
top. The configuration this ends in is exactly `layer_machine`'s entry. -/
theorem handoffPass_run (sms tbl prev rest seq np : List WSym) (delim : WSym) (w : WSt)
    (hprev : ∀ x ∈ prev, x ≠ WSym.esep)
    (hnp : (np = [] ∧ delim = WSym.esep) ∨ (np = [WSym.wmark] ∧ delim = WSym.wmark)) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ 2 * prev.length + 2 * seq.length + tbl.length + sms.length + 10 ∧
      RunsTo wProgram j
        (wcfg .v0 w (wska [] tbl.reverse seq sms.reverse
          (prev ++ WSym.esep :: rest) [] [] [] np []))
        (wcfg .y0 w' (wska [] [] [] []
          (prev ++ WSym.esep :: (seq ++ WSym.esep :: WSym.esep :: delim
            :: (sms ++ WSym.ssep :: (tbl ++ rest)))) [] [] [] [] [])) := by
  -- the frozen previous layer, aside
  obtain ⟨w1, h1⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.v0)
    (cont := WLbl.v1) rfl (by decide) prev hprev rest w
    (wska [] tbl.reverse seq sms.reverse (prev ++ WSym.esep :: rest) [] [] [] np []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h1
  -- the table and the declaration records, below the marks
  have h2 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.v1)
    (cont := WLbl.v2) (upd := fun w => { w with sym := none }) rfl (by decide) tbl.reverse w1
    (wska [] tbl.reverse seq sms.reverse rest prev.reverse [] [] np []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h2
  have h3 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.v2) (L' := WLbl.v3) rfl
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] seq sms.reverse (tbl ++ rest) prev.reverse [] [] np [])
  simp only [wska_at_cand, wska_cand] at h3
  have h4 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.v3)
    (cont := WLbl.v4) (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] seq sms.reverse (WSym.ssep :: (tbl ++ rest)) prev.reverse [] [] np []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h4
  -- the two marks the layer run reads below its input, and the delimiter the frame asked for
  obtain ⟨w5, h5⟩ : ∃ (w5 : WSt), RunsTo wProgram 1
      (wcfg .v4 { sym := none, eq := w1.eq, hit := w1.hit }
        (wska [] [] seq [] (sms ++ WSym.ssep :: (tbl ++ rest)) prev.reverse [] [] np []))
      (wcfg .v5 w5 (wska [] [] seq []
        (WSym.esep :: WSym.esep :: delim :: (sms ++ WSym.ssep :: (tbl ++ rest)))
        prev.reverse [] [] [] [])) := by
    rcases hnp with ⟨hn, hd⟩ | ⟨hn, hd⟩
    · subst hn
      subst hd
      have h := step_v4_nil { sym := none, eq := w1.eq, hit := w1.hit }
        (wska [] [] seq [] (sms ++ WSym.ssep :: (tbl ++ rest)) prev.reverse [] [] [] []) rfl
      simp only [wska_at_cand, wska_cand] at h
      exact ⟨_, RunsTo.one h⟩
    · subst hn
      subst hd
      have h := step_v4_wmark { sym := none, eq := w1.eq, hit := w1.hit }
        (wska [] [] seq [] (sms ++ WSym.ssep :: (tbl ++ rest)) prev.reverse [] [] [WSym.wmark]
          []) [] rfl
      simp only [wska_at_cand, wska_npre, wska_cand] at h
      exact ⟨_, RunsTo.one h⟩
  -- the sequence, moved across in two passes, so its order is preserved
  have h6 := xfer_run (src := WStk.str) (dst := WStk.obk) (self := WLbl.v5)
    (cont := WLbl.v6) (upd := fun w => { w with sym := none }) rfl (by decide) seq
    w5
    (wska [] [] seq []
      (WSym.esep :: WSym.esep :: delim :: (sms ++ WSym.ssep :: (tbl ++ rest)))
      prev.reverse [] [] [] []) rfl
  simp only [wska_at_obk, wska_str, wska_obk, List.append_nil] at h6
  have h7 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.v6)
    (cont := WLbl.v7) (upd := fun w => { w with sym := none }) rfl (by decide) seq.reverse
    { sym := none, eq := w5.eq, hit := w5.hit }
    (wska [] [] [] []
      (WSym.esep :: WSym.esep :: delim :: (sms ++ WSym.ssep :: (tbl ++ rest)))
      prev.reverse [] seq.reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.v7) (L' := WLbl.v8) rfl
    { sym := none, eq := w5.eq, hit := w5.hit }
    (wska [] [] [] []
      (seq ++ WSym.esep :: WSym.esep :: delim :: (sms ++ WSym.ssep :: (tbl ++ rest)))
      prev.reverse [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h8
  -- and the previous layer on top, where the layer run starts
  have h9 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.v8)
    (cont := WLbl.y0) (upd := fun w => { w with sym := none }) rfl (by decide) prev.reverse
    { sym := none, eq := w5.eq, hit := w5.hit }
    (wska [] [] [] []
      (WSym.esep
        :: (seq ++ WSym.esep :: WSym.esep :: delim :: (sms ++ WSym.ssep :: (tbl ++ rest))))
      prev.reverse [] [] [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h9
  have c2 := RunsTo.trans h1 h2
  have c3 := RunsTo.trans c2 (RunsTo.one h3)
  have c4 := RunsTo.trans c3 h4
  have c5 := RunsTo.trans c4 h5
  have c6 := RunsTo.trans c5 h6
  have c7 := RunsTo.trans c6 h7
  have c8 := RunsTo.trans c7 (RunsTo.one h8)
  have hchain := RunsTo.trans c8 h9
  exact ⟨_, _, by omega, hchain⟩

/-! ## The whole sequence, one declaration at a time

The loop is the machine's own: each turn ends in the slot run, and the slot run's exit comes back
to the driver's look. The accumulator is newest-first, so the last pass lays the sequence down in
declaration order; what it denotes is `maskSeqSyms` of the declarations' edge masks, with one
slot per declaration — the empty ones included. -/

theorem seq_loop (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (NT ST SS KQ WG STL ME SLM SQ : Nat)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ) :
    ∀ (qs : List (Nat ⊕ Nat)) (acc accOut sl om rest : List WSym) (w : WSt),
      ((om = [] ∧ sl = [] ∧ accOut = acc)
        ∨ (om = [WSym.smark] ∧ accOut = WSym.dmark :: WSym.ssep :: (sl.reverse ++ acc))) →
      (∀ q ∈ qs, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
        ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
        ∧ (Obligation.edgesFrom A q γ).length ≤ ME
        ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
        ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
            ∧ (encListWith encState e.targets).length ≤ ST
            ∧ (stateStore e.targets).length ≤ SS)) →
      (stateStore qs).length ≤ (stateStore states).length →
      sl.length ≤ SLM → (∀ x ∈ accOut, x ≠ WSym.esep) →
      accOut.length + (maskSeqSyms (qs.map fun q => edgeMasks states A q γ)).length ≤ SQ →
      ∃ (j : Nat) (w' : WSt),
        j ≤ qs.length * seqStepBound states.length NT ST (stateStore states).length SS KQ WG
              (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
              (encNat γ).length SLM
            + seqFinishBound (stateStore states).length (edgeStore A.edges).length
              (encNat γ).length SLM SQ ∧
        RunsTo wProgram j
          (wcfg .p0 w (wska [] [] sl []
            (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
              :: (stateStore qs ++ WSym.ssep
                :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))))) [] om
            [] [] []))
          (wcfg .rx w' (wska [] (edgeStore A.edges).reverse
            (accOut.reverse ++ maskSeqSyms (qs.map fun q => edgeMasks states A q γ))
            (stateStore states).reverse rest [] [] [] [] [])) := by
  have hlt : ∀ x ∈ keySyms (encNat γ), x ≠ WSym.ssep := by
    intro x hx
    obtain ⟨t, _, ht⟩ := List.mem_map.1 hx
    rw [← ht]
    exact fun hc => by simp at hc
  intro qs
  induction qs with
  | nil =>
    intro acc accOut sl om rest w hom _ _ hsl hao hSQ
    rw [show stateStore ([] : List (Nat ⊕ Nat)) = [] from rfl, List.nil_append]
    simp only [List.map_nil, maskSeqSyms_nil, List.append_nil, List.length_nil,
      Nat.zero_mul, Nat.zero_add] at hSQ ⊢
    -- the declaration records and the table parked, and no declaration left
    obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.p0)
      (cont := WLbl.p1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
      (edgeStore A.edges ++ WSym.esep :: WSym.ssep
        :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))) w
      (wska [] [] sl []
        (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep :: WSym.ssep
          :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest)))) [] om
        [] [] []) rfl
    simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h1
    obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.p1)
      (cont := WLbl.p2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_esep _)
      (WSym.ssep :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))) w1
      (wska [] [] sl (stateStore states).reverse
        (edgeStore A.edges ++ WSym.esep :: WSym.ssep
          :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))) [] om
        [] [] []) rfl
    simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h2
    have h3 := step_scanRecS_ssep (L := WLbl.p2) (src := WStk.cand) (dst := WStk.obk)
      (self := WLbl.p2) (cont := WLbl.p3) (done := WLbl.r0) rfl w2
      (wska [] (edgeStore A.edges).reverse sl (stateStore states).reverse
        (WSym.ssep :: (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))) [] om
        [] [] []) (keySyms (encNat γ) ++ WSym.ssep :: (acc ++ WSym.esep :: rest))
      (wska_at_cand ..)
    rw [wska_cand] at h3
    obtain ⟨j4, w4, hj4, h4⟩ := seqFinish_run (stateStore states) (edgeStore A.edges)
      (keySyms (encNat γ)) acc accOut rest sl om { w2 with sym := some WSym.ssep } hlt hao hom
    have c1 := RunsTo.trans h1 h2
    have c2 := RunsTo.trans c1 (RunsTo.one h3)
    have hchain := RunsTo.trans c2 h4
    refine ⟨_, _, ?_, hchain⟩
    simp only [seqFinishBound, keySyms_length] at hj4 ⊢
    omega
  | cons q qs ih =>
    intro acc accOut sl om rest w hom hq hiter hsl hao hSQ
    obtain ⟨hhd, hkq, hstl, hme, hslm, hsz⟩ := hq q (List.mem_cons_self ..)
    have hiter' : (stateStore qs).length ≤ (stateStore states).length := by
      rw [stateStore_cons, List.length_append, List.length_cons] at hiter
      omega
    -- this declaration's slot, and the driver back at its look
    obtain ⟨j1, w1, hj1, h1⟩ := seqIter_run states A γ WG KQ NT ST SS q qs acc accOut sl om
      rest w hom hhd hW hKQ hsz
    -- and the rest of them
    obtain ⟨j2, w2, hj2, h2⟩ := ih accOut
      (WSym.dmark :: WSym.ssep
        :: ((storeSyms ((edgeMasks states A q γ).map maskToks)).reverse ++ accOut))
      (storeSyms ((edgeMasks states A q γ).map maskToks)) [WSym.smark] rest w1
      (Or.inr ⟨rfl, rfl⟩) (fun p hp => hq p (List.mem_cons_of_mem q hp)) hiter' hslm
      (by
        intro x hx
        rcases List.mem_cons.1 hx with hx | hx
        · rw [hx]; exact fun hc => by simp at hc
        · rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]; exact fun hc => by simp at hc
          · rcases List.mem_append.1 hx with hx | hx
            · exact storeSyms_no_esep _ x (List.mem_reverse.1 hx)
            · exact hao x hx)
      (by
        rw [List.map_cons, maskSeqSyms_cons_length] at hSQ
        simp only [List.length_cons, List.length_append, List.length_reverse]
        omega)
    have hres : (WSym.dmark :: WSym.ssep
            :: ((storeSyms ((edgeMasks states A q γ).map maskToks)).reverse ++ accOut)).reverse
          ++ maskSeqSyms (qs.map fun p => edgeMasks states A p γ)
        = accOut.reverse ++ maskSeqSyms ((q :: qs).map fun p => edgeMasks states A p γ) := by
      rw [List.map_cons, maskSeqSyms_cons, List.reverse_cons, List.reverse_cons,
        List.reverse_append, List.reverse_reverse]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hres] at h2
    have hchain := RunsTo.trans h1 h2
    refine ⟨_, _, ?_, hchain⟩
    have hmono := slotBound_mono (W := states.length) (NT := NT) (ST := ST)
      (SM := (stateStore states).length) (SS := SS) (KQ := KQ) (WG := WG)
      (N := (A.edges.map encEdge).length) (SL := (edgeStore A.edges).length)
      hstl hme hhd
    simp only [List.length_cons, Nat.succ_mul, seqStepBound] at hj2 ⊢
    omega

/-! ## The producer

Given the frozen encoded edge store, the declaration records twice — the copy that is handed back
and the copy the loop reads — and the encoded letter, the machine produces exactly the serialized
mask sequence a layer run reads: `maskSeqSyms` of every declaration's `edgeMasks`, one slot per
declaration in declaration order. **No mask is supplied**: every mask in the output is written by
the converter from a record of the store the machine was handed, and every head is built at
runtime from a declaration record and the letter. -/

theorem maskSeq_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) (γ : Nat)
    (NT ST SS KQ WG STL ME SLM SQ : Nat) (rest : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hq : ∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
      ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
      ∧ (Obligation.edgesFrom A q γ).length ≤ ME
      ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
      ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
          ∧ (encListWith encState e.targets).length ≤ ST
          ∧ (stateStore e.targets).length ≤ SS))
    (hSQ : (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ)
    (hrest : ∀ x ∈ rest.head?, x ≠ WSym.lmark ∧ x ≠ WSym.wmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ seqBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
            (encNat γ).length SLM SQ ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore states ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep :: rest)))) [] []
          [] [] []))
        (whlt w' (wska [] [] (maskSeqSyms (states.map fun q => edgeMasks states A q γ)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)) [] [] [] [] [])) := by
  obtain ⟨j, w1, hj, h⟩ := seq_loop states A γ NT ST SS KQ WG STL ME SLM SQ hW hKQ states
    [] [] [] [] rest w (Or.inl ⟨rfl, rfl, rfl⟩) hq (le_refl _) (by simp) (by simp)
    (by simpa using hSQ)
  simp only [List.reverse_nil, List.nil_append] at h
  obtain ⟨j2, w2, hj2, h2⟩ := seqHalt_run (stateStore states) (edgeStore A.edges) rest
    (maskSeqSyms (states.map fun q => edgeMasks states A q γ)) w1 hrest
  refine ⟨j + j2, w2, ?_, RunsTo.trans h h2⟩
  simp only [seqBound, seqHaltBound]
  omega

/-! ## A whole letter, end to end

The producer's true finish is routed into the layer run **in the same machine**: with the
producer's exit mark below the frozen previous layer in the frame, the look at `.rx` hands the
sequence over instead of halting, and the next layer comes out. Nothing moves the intermediate
sequence from outside: the transport is `2 * SP + 2 * SQ + SL + SM + 11` transitions of this
machine, counted in the bound.

The per-letter semantics and the canonical caps are the layer run's own (`layer_machine`,
`layer_table`) — reused, not reproved. -/

theorem letter_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (NT ST SS KQ WG STL ME SLM SQ NB K : Nat) (rest : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hq : ∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
      ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
      ∧ (Obligation.edgesFrom A q γ).length ≤ ME
      ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
      ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
          ∧ (encListWith encState e.targets).length ≤ ST
          ∧ (stateStore e.targets).length ≤ SS))
    (hSQ : (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ letterBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
            (encNat γ).length SLM SQ (layerSyms stores).length NB K ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore states ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep
                :: WSym.lmark :: (layerSyms stores ++ WSym.esep :: rest))))) [] []
          [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (layerSyms stores ++ WSym.esep
            :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (fun q => ((Obligation.edgesFrom A q γ).flatMap fun e =>
        Obligation.joinAll states ent e.targets (Obligation.joinStart states)).dedup) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  -- the sequence, produced from the frozen store and the declaration records
  obtain ⟨j1, w1, hj1, h1⟩ := seq_loop states A γ NT ST SS KQ WG STL ME SLM SQ hW hKQ states
    [] [] [] [] (WSym.lmark :: (layerSyms stores ++ WSym.esep :: rest)) w
    (Or.inl ⟨rfl, rfl, rfl⟩) hq (le_refl _) (by simp) (by simp) (by simpa using hSQ)
  simp only [List.reverse_nil, List.nil_append] at h1
  -- handed across, in this machine, with its order preserved
  have h2a := step_rx_lmark w1
    (wska [] (edgeStore A.edges).reverse
      (maskSeqSyms (states.map fun q => edgeMasks states A q γ)) (stateStore states).reverse
      (WSym.lmark :: ((layerSyms stores) ++ WSym.esep :: rest)) [] [] [] [] [])
    ((layerSyms stores) ++ WSym.esep :: rest) rfl
  rw [wska_cand] at h2a
  obtain ⟨j2, w2, hj2, h2⟩ := handoffPass_run (stateStore states) (edgeStore A.edges)
    (layerSyms stores) rest (maskSeqSyms (states.map fun q => edgeMasks states A q γ)) [] WSym.esep
    { w1 with sym := some WSym.lmark } (layerSyms_no_esep _) (Or.inl ⟨rfl, rfl⟩)

  -- and the layer run the sequence was produced for
  obtain ⟨j3, w3, out, hj3, h3, hlen, hsem, hok', hnd, hsz⟩ :=
    layer_machine states A stores ent γ NB K SQ
      (WSym.esep :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest))) w2
      hlenS hok hden hcan hK hSQ (by simp)
  refine ⟨j1 + 1 + j2 + j3, w3, out, ?_,
    RunsTo.trans (RunsTo.trans (RunsTo.trans h1 (RunsTo.one h2a)) h2) h3, hlen, hsem, hok',
    hnd, hsz⟩
  simp only [letterBound, seqHandoffBound]
  omega

/-- **And against `Obligation.layer` itself.** The same run, stated over a table: every
declaration's entry in the layer the machine leaves has exactly the members
`Obligation.layer states A tab γ` gives it — pointwise, in any order, which is what `LayerDen`
says and what the next letter's run needs. The previous layer goes in serialized, the next comes
out serialized in the same representation, and the frozen edge store and the declaration records
come back for the pending letters. -/
theorem letter_table (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (tab : Obligation.Table (Nat ⊕ Nat)) (γ : Nat)
    (NT ST SS KQ WG STL ME SLM SQ NB K : Nat) (rest : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hq : ∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
      ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
      ∧ (Obligation.edgesFrom A q γ).length ≤ ME
      ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
      ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
          ∧ (encListWith encState e.targets).length ≤ ST
          ∧ (stateStore e.targets).length ≤ SS))
    (hSQ : (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ)
    (hcanon : ∀ p, ∀ T ∈ Obligation.tableLookup tab p, T = Saturation.canon states T)
    (hNB : ∀ p, (Obligation.tableLookup tab p).length ≤ NB)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ letterBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
            (encNat γ).length SLM SQ (layerSyms (layerStores states tab)).length NB K ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore states ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep
                :: WSym.lmark
                  :: (layerSyms (layerStores states tab) ++ WSym.esep :: rest))))) [] []
          [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (layerSyms (layerStores states tab) ++ WSym.esep
            :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup (Obligation.layer states A tab γ)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  obtain ⟨j1, w1, hj1, h1⟩ := seq_loop states A γ NT ST SS KQ WG STL ME SLM SQ hW hKQ states
    [] [] [] [] (WSym.lmark :: (layerSyms (layerStores states tab) ++ WSym.esep :: rest)) w
    (Or.inl ⟨rfl, rfl, rfl⟩) hq (le_refl _) (by simp) (by simp) (by simpa using hSQ)
  simp only [List.reverse_nil, List.nil_append] at h1
  have h2a := step_rx_lmark w1
    (wska [] (edgeStore A.edges).reverse
      (maskSeqSyms (states.map fun q => edgeMasks states A q γ)) (stateStore states).reverse
      (WSym.lmark :: ((layerSyms (layerStores states tab)) ++ WSym.esep :: rest)) [] [] [] [] [])
    ((layerSyms (layerStores states tab)) ++ WSym.esep :: rest) rfl
  rw [wska_cand] at h2a
  obtain ⟨j2, w2, hj2, h2⟩ := handoffPass_run (stateStore states) (edgeStore A.edges)
    (layerSyms (layerStores states tab)) rest (maskSeqSyms (states.map fun q => edgeMasks states A q γ)) [] WSym.esep
    { w1 with sym := some WSym.lmark } (layerSyms_no_esep _) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨j3, w3, out, hj3, h3, hlen, hsem, hok', hnd, hsz⟩ :=
    layer_table states A tab γ NB K SQ
      (WSym.esep :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest))) w2
      hcanon hNB hcan hK hSQ (by simp)
  refine ⟨j1 + 1 + j2 + j3, w3, out, ?_,
    RunsTo.trans (RunsTo.trans (RunsTo.trans h1 (RunsTo.one h2a)) h2) h3, hlen, hsem, hok',
    hnd, hsz⟩
  simp only [letterBound, seqHandoffBound]
  omega

/-! ## A letter as a continuation

The same letter run, with the word driver's mark in the frame: the sequence producer's look hands
the sequence to the layer run as before, but the handoff leaves **that** mark below the spent
layer, so the layer run's own look comes back to the word driver instead of halting. -/

theorem letter_cont (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (stores : List (List (List Bool))) (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat)))
    (γ : Nat) (NT ST SS KQ WG STL ME SLM SQ NB K : Nat) (rest : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hq : ∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
      ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
      ∧ (Obligation.edgesFrom A q γ).length ≤ ME
      ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
      ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
          ∧ (encListWith encState e.targets).length ≤ ST
          ∧ (stateStore e.targets).length ≤ SS))
    (hSQ : (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ)
    (hlenS : stores.length = states.length) (hok : LayerOK states stores NB)
    (hden : LayerDen states stores ent)
    (hcan : ∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
      e.targets = Saturation.canon states e.targets)
    (hK : ∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ letterBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME
            (encNat γ).length SLM SQ (layerSyms stores).length NB K ∧
      RunsTo wProgram j
        (wcfg .p0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (stateStore states ++ WSym.ssep
              :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep
                :: WSym.wmark :: (layerSyms stores ++ WSym.esep :: rest))))) [] []
          [] [] []))
        (wcfg .g0 w' (wska [] [] (layerSyms out) (layerSyms stores).reverse
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)) [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (fun q => ((Obligation.edgesFrom A q γ).flatMap fun e =>
        Obligation.joinAll states ent e.targets (Obligation.joinStart states)).dedup) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  -- the sequence, produced from the frozen store and the declaration records
  obtain ⟨j1, w1, hj1, h1⟩ := seq_loop states A γ NT ST SS KQ WG STL ME SLM SQ hW hKQ states
    [] [] [] [] (WSym.wmark :: (layerSyms stores ++ WSym.esep :: rest)) w
    (Or.inl ⟨rfl, rfl, rfl⟩) hq (le_refl _) (by simp) (by simp) (by simpa using hSQ)
  simp only [List.reverse_nil, List.nil_append] at h1
  -- the look: handed on, and the mark that brings the layer run back to the word driver
  have h2a := step_rx_wmark w1
    (wska [] (edgeStore A.edges).reverse
      (maskSeqSyms (states.map fun q => edgeMasks states A q γ)) (stateStore states).reverse
      (WSym.wmark :: (layerSyms stores ++ WSym.esep :: rest)) [] [] [] [] [])
    (layerSyms stores ++ WSym.esep :: rest) rfl
  simp only [wska_at_npre, wska_cand, wska_npre] at h2a
  obtain ⟨j2, w2, hj2, h2⟩ := handoffPass_run (stateStore states) (edgeStore A.edges)
    (layerSyms stores) rest (maskSeqSyms (states.map fun q => edgeMasks states A q γ))
    [WSym.wmark] WSym.wmark { w1 with sym := some WSym.wmark } (layerSyms_no_esep _)
    (Or.inr ⟨rfl, rfl⟩)
  -- the layer run, which comes back to the driver's own look
  obtain ⟨j3, w3, out, hj3, h3, hlen, hsem, hok', hnd, hsz⟩ :=
    layer_cont states A stores ent γ NB K SQ
      (WSym.wmark :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest))) w2
      hlenS hok hden hcan hK hSQ
  have h4 := step_x2d_wmark w3
    (wska [] [] (layerSyms out) (layerSyms stores).reverse
      (WSym.wmark :: (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)))
      [] [] [] [] [])
    (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ rest)) rfl
  rw [wska_cand] at h4
  refine ⟨j1 + 1 + j2 + j3 + 1, _, out, ?_,
    RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans h1 (RunsTo.one h2a)) h2) h3)
      (RunsTo.one h4), hlen, hsem, hok', hnd, hsz⟩
  simp only [letterBound, seqHandoffBound]
  omega

/-! ## One letter of the word, and the frame rebuilt for the next

The spent layer is discarded, the declaration records are duplicated — the letter run consumes
one copy — the layer just computed is moved off the store stack and into the frame in **two**
passes, so its order survives, the next letter is taken off the framed word, and the letters
still to come are put back. -/

theorem wordStep_run (sms tbl prev sp wrest outer : List WSym) (γ : Nat) (w : WSt)
    (hsms : ∀ x ∈ sms, x ≠ WSym.ssep) (htbl : ∀ x ∈ tbl, x ≠ WSym.esep)
    (hwrest : ∀ x ∈ wrest, x ≠ WSym.ssep) :
    ∃ (w' : WSt),
      RunsTo wProgram
        (sp.length + 3 * sms.length + 2 * tbl.length + 2 * (encNat γ).length
          + 2 * wrest.length + 2 * prev.length + 18)
        (wcfg .g0 w (wska [] [] prev sp
          (sms ++ WSym.ssep :: (tbl ++ WSym.esep
            :: (recSyms (encNat γ) ++ wrest ++ WSym.ssep :: outer))) [] [] [] [] []))
        (wcfg .p0 w' (wska [] [] [] []
          (sms ++ WSym.ssep :: (tbl ++ WSym.esep :: (sms ++ WSym.ssep
            :: (keySyms (encNat γ) ++ WSym.ssep :: WSym.esep :: WSym.wmark
              :: (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer)))))) [] []
          [] [] [])) := by
  have hsplit : recSyms (encNat γ) ++ wrest ++ WSym.ssep :: outer
      = (encNat γ).map WSym.tok ++ WSym.sep :: (wrest ++ WSym.ssep :: outer) := by
    rw [recSyms, List.append_assoc, List.append_assoc, List.singleton_append]
  -- the spent layer, discarded
  have h0 := drain_run (src := WStk.sbk) (self := WLbl.g0) (cont := WLbl.g1) rfl sp w
    (wska [] [] prev sp
      (sms ++ WSym.ssep :: (tbl ++ WSym.esep
        :: (recSyms (encNat γ) ++ wrest ++ WSym.ssep :: outer))) [] [] [] [] []) rfl
  simp only [wska_sbk] at h0
  -- the declaration records, duplicated
  obtain ⟨w1, h1⟩ := scanStore2_run (src := WStk.cand) (d1 := WStk.kbk) (d2 := WStk.sbk)
    (self := WLbl.g1) (cont := WLbl.g2) rfl (by decide) (by decide) (by decide) sms hsms
    (tbl ++ WSym.esep :: (recSyms (encNat γ) ++ wrest ++ WSym.ssep :: outer))
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] prev []
      (sms ++ WSym.ssep :: (tbl ++ WSym.esep
        :: (recSyms (encNat γ) ++ wrest ++ WSym.ssep :: outer))) [] [] [] [] []) rfl
  simp only [wska_at_kbk, wska_at_sbk, wska_cand, wska_kbk, wska_sbk, List.append_nil] at h1
  -- the frozen table, parked
  obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.g2)
    (cont := WLbl.g3) rfl (by decide) tbl htbl
    (recSyms (encNat γ) ++ wrest ++ WSym.ssep :: outer) w1
    (wska [] sms.reverse prev sms.reverse
      (tbl ++ WSym.esep :: (recSyms (encNat γ) ++ wrest ++ WSym.ssep :: outer)) [] [] []
      [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h2
  -- the next letter
  obtain ⟨w3, h3⟩ := scanRecS_run (src := WStk.cand) (dst := WStk.npre) (self := WLbl.g3)
    (cont := WLbl.g4) (done := WLbl.g18) rfl (by decide) (encNat γ)
    (wrest ++ WSym.ssep :: outer) w2
    (wska [] sms.reverse prev sms.reverse
      (recSyms (encNat γ) ++ wrest ++ WSym.ssep :: outer) [] [] tbl.reverse [] [])
    (by rw [wska_at_cand, hsplit])
  simp only [wska_at_npre, wska_cand, wska_npre, List.append_nil] at h3
  -- the letters still to come, parked
  obtain ⟨w4, h4⟩ := scanStore_run (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.g4)
    (cont := WLbl.g5) rfl (by decide) wrest hwrest outer w3
    (wska [] sms.reverse prev sms.reverse (wrest ++ WSym.ssep :: outer) [] [] tbl.reverse
      ((encNat γ).map WSym.tok).reverse []) rfl
  simp only [wska_at_pbk, wska_cand, wska_pbk, List.append_nil] at h4
  -- and the frame rebuilt from the bottom
  have h5 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.g5) (L' := WLbl.g6) rfl w4
    (wska [] sms.reverse prev sms.reverse outer [] [] tbl.reverse
      ((encNat γ).map WSym.tok).reverse wrest.reverse)
  simp only [wska_at_cand, wska_cand] at h5
  have h6 := xfer_run (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.g6)
    (cont := WLbl.g7) (upd := fun w => { w with sym := none }) rfl (by decide) wrest.reverse w4
    (wska [] sms.reverse prev sms.reverse (WSym.ssep :: outer) [] [] tbl.reverse
      ((encNat γ).map WSym.tok).reverse wrest.reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h6
  have h7 := step_push2 (k := WStk.cand) (x := WSym.esep) (y := WSym.esep) (L := WLbl.g7)
    (L' := WLbl.g8) rfl { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse prev sms.reverse (wrest ++ WSym.ssep :: outer) [] [] tbl.reverse
      ((encNat γ).map WSym.tok).reverse [])
  simp only [wska_at_cand, wska_cand] at h7
  -- the layer just computed, moved across in two passes
  have h8 := xfer_run (src := WStk.str) (dst := WStk.cbk) (self := WLbl.g8)
    (cont := WLbl.g9) (upd := fun w => { w with sym := none }) rfl (by decide) prev
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse prev sms.reverse
      (WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer)) [] [] tbl.reverse
      ((encNat γ).map WSym.tok).reverse []) rfl
  simp only [wska_at_cbk, wska_str, wska_cbk, List.append_nil] at h8
  have h9 := xfer_run (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.g9)
    (cont := WLbl.g10) (upd := fun w => { w with sym := none }) rfl (by decide) prev.reverse
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse [] sms.reverse
      (WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer)) prev.reverse [] tbl.reverse
      ((encNat γ).map WSym.tok).reverse []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h9
  have h10 := step_push3 (k := WStk.cand) (x := WSym.wmark) (y := WSym.esep) (z := WSym.ssep)
    (L := WLbl.g10) (L' := WLbl.g11) rfl { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse [] sms.reverse
      (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer)) [] [] tbl.reverse
      ((encNat γ).map WSym.tok).reverse [])
  simp only [wska_at_cand, wska_cand] at h10
  -- this letter, the records the run consumes, the table, and the records handed back
  have h11 := xfer_run (src := WStk.npre) (dst := WStk.cand) (self := WLbl.g11)
    (cont := WLbl.g12) (upd := fun w => { w with sym := none }) rfl (by decide)
    ((encNat γ).map WSym.tok).reverse { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse [] sms.reverse
      (WSym.ssep :: WSym.esep :: WSym.wmark
        :: (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer))) [] []
      tbl.reverse ((encNat γ).map WSym.tok).reverse []) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse,
    List.length_reverse, List.length_map] at h11
  have h12 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.g12) (L' := WLbl.g13)
    rfl { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse [] sms.reverse
      ((encNat γ).map WSym.tok ++ WSym.ssep :: WSym.esep :: WSym.wmark
        :: (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer))) [] []
      tbl.reverse [] [])
  simp only [wska_at_cand, wska_cand] at h12
  have h13 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.g13)
    (cont := WLbl.g14) (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse [] sms.reverse
      (WSym.ssep :: ((encNat γ).map WSym.tok ++ WSym.ssep :: WSym.esep :: WSym.wmark
        :: (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer)))) [] []
      tbl.reverse [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h13
  have h14 := step_pushc (k := WStk.cand) (x := WSym.esep) (L := WLbl.g14) (L' := WLbl.g15)
    rfl { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse [] []
      (sms ++ WSym.ssep :: ((encNat γ).map WSym.tok ++ WSym.ssep :: WSym.esep :: WSym.wmark
        :: (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer)))) [] []
      tbl.reverse [] [])
  simp only [wska_at_cand, wska_cand] at h14
  have h15 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.g15)
    (cont := WLbl.g16) (upd := fun w => { w with sym := none }) rfl (by decide) tbl.reverse
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse [] []
      (WSym.esep :: (sms ++ WSym.ssep :: ((encNat γ).map WSym.tok ++ WSym.ssep :: WSym.esep
        :: WSym.wmark :: (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer)))))
      [] [] tbl.reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h15
  have h16 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.g16) (L' := WLbl.g17)
    rfl { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse [] []
      (tbl ++ WSym.esep :: (sms ++ WSym.ssep :: ((encNat γ).map WSym.tok ++ WSym.ssep
        :: WSym.esep :: WSym.wmark
          :: (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer))))) [] []
      [] [] [])
  simp only [wska_at_cand, wska_cand] at h16
  have h17 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.g17)
    (cont := WLbl.p0) (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := w4.eq, hit := w4.hit }
    (wska [] sms.reverse [] []
      (WSym.ssep :: (tbl ++ WSym.esep :: (sms ++ WSym.ssep :: ((encNat γ).map WSym.tok
        ++ WSym.ssep :: WSym.esep :: WSym.wmark
          :: (prev ++ WSym.esep :: WSym.esep :: (wrest ++ WSym.ssep :: outer)))))) [] []
      [] [] []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h17
  have c0 := RunsTo.trans h0 h1
  have c1 := RunsTo.trans c0 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 (RunsTo.one h5)
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 (RunsTo.one h7)
  have c7 := RunsTo.trans c6 h8
  have c8 := RunsTo.trans c7 h9
  have c9 := RunsTo.trans c8 (RunsTo.one h10)
  have c10 := RunsTo.trans c9 h11
  have c11 := RunsTo.trans c10 (RunsTo.one h12)
  have c12 := RunsTo.trans c11 h13
  have c13 := RunsTo.trans c12 (RunsTo.one h14)
  have c14 := RunsTo.trans c13 h15
  have c15 := RunsTo.trans c14 (RunsTo.one h16)
  have hchain := RunsTo.trans c15 h17
  have hcount : sp.length + 1 + (sms.length + 1) + (tbl.length + 1)
        + ((encNat γ).length + 1) + (wrest.length + 1) + 1 + (wrest.length + 1) + 1
        + (prev.length + 1) + (prev.length + 1) + 1 + ((encNat γ).length + 1) + 1
        + (sms.length + 1) + 1 + (tbl.length + 1) + 1 + (sms.length + 1)
      = sp.length + 3 * sms.length + 2 * tbl.length + 2 * (encNat γ).length
        + 2 * wrest.length + 2 * prev.length + 18 := by omega
  exact ⟨_, hcount ▸ hchain⟩

/-! ## The word is spent

The spare copy of the declaration records is dropped, the frozen table and the records go back in
the frame, and the machine halts with the layer the word leads to on the store stack. -/

theorem step_gdp_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .gdp w s) = some (wcfg .g19 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .gdp) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_gdp_other (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.rmark) (hx2 : x ≠ WSym.zmark) :
    TM2.step wProgram (wcfg .gdp w s) = some (wcfg .g19 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .gdp) w s) = _
  have hb : ((some x == some WSym.rmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  have hb2 : ((some x == some WSym.zmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx2
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, hb2,
    Option.isNone_some, Bool.cond_false, Option.getD_some, Function.update_idem,
    Function.update_self]
  rw [← h, upd_id]
  rfl

/-- **The finish, dispatched**: the frame's own mark routes the suffix table the driver computed
into the target step, instead of halting. -/
theorem step_gdp_rmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.rmark :: xs) :
    TM2.step wProgram (wcfg .gdp w s)
      = some (wcfg .rt0 { w with sym := some WSym.rmark }
          (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .gdp) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

theorem wordFinish_run (sms tbl prev outer : List WSym) (w : WSt)
    (houter : ∀ x ∈ outer.head?, x ≠ WSym.rmark ∧ x ≠ WSym.zmark) :
    ∃ (w' : WSt),
      RunsTo wProgram (2 * sms.length + tbl.length + 6)
        (wcfg .g18 w (wska [] sms.reverse prev sms.reverse outer [] [] tbl.reverse [] []))
        (whlt w' (wska [] [] prev [] (sms ++ WSym.ssep :: (tbl ++ outer)) [] [] [] [] [])) := by
  have h0 := drain_run (src := WStk.kbk) (self := WLbl.g18) (cont := WLbl.gdp) rfl sms.reverse w
    (wska [] sms.reverse prev sms.reverse outer [] [] tbl.reverse [] []) rfl
  simp only [wska_kbk, List.length_reverse] at h0
  obtain ⟨wd, hd⟩ : ∃ wd, TM2.step wProgram (wcfg .gdp { sym := none, eq := w.eq, hit := w.hit }
      (wska [] [] prev sms.reverse outer [] [] tbl.reverse [] []))
      = some (wcfg .g19 wd (wska [] [] prev sms.reverse outer [] [] tbl.reverse [] [])) := by
    cases outer with
    | nil => exact ⟨_, step_gdp_nil _ _ (wska_at_cand ..)⟩
    | cons x xs =>
      exact ⟨_, step_gdp_other _ _ x xs (wska_at_cand ..) (houter x (by simp)).1
        (houter x (by simp)).2⟩
  have h1 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.g19)
    (cont := WLbl.g20) (upd := fun w => { w with sym := none }) rfl (by decide) tbl.reverse wd
    (wska [] [] prev sms.reverse outer [] [] tbl.reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h1
  have h2 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.g20) (L' := WLbl.g21) rfl
    { sym := none, eq := wd.eq, hit := wd.hit }
    (wska [] [] prev sms.reverse (tbl ++ outer) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h2
  have h3 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.g21)
    (cont := WLbl.g22) (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := wd.eq, hit := wd.hit }
    (wska [] [] prev sms.reverse (WSym.ssep :: (tbl ++ outer)) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h3
  have h4 := step_hlt (L := WLbl.g22) rfl { sym := none, eq := wd.eq, hit := wd.hit }
    (wska [] [] prev [] (sms ++ WSym.ssep :: (tbl ++ outer)) [] [] [] [] [])
  have c1 := RunsTo.trans h0 (RunsTo.one hd)
  have c2 := RunsTo.trans c1 h1
  have c3 := RunsTo.trans c2 (RunsTo.one h2)
  have c4 := RunsTo.trans c3 h3
  have hchain := RunsTo.trans c4 (RunsTo.one h4)
  have hcount : sms.length + 1 + 1 + (tbl.length + 1) + 1 + (sms.length + 1) + 1
      = 2 * sms.length + tbl.length + 6 := by omega
  exact ⟨_, hcount ▸ hchain⟩

/-- **The finish, continued.** With the rule continuation's mark on the frame the driver does not
halt: the declaration records and the frozen table are still in hand, the suffix table it computed
is still on the store stack, and the route into the target step takes over. -/
theorem wordFinish_cont (sms tbl prev outer : List WSym) (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (sms.length + 2)
        (wcfg .g18 w (wska [] sms.reverse prev sms.reverse (WSym.rmark :: outer) [] []
          tbl.reverse [] []))
        (wcfg .rt0 w' (wska [] [] prev sms.reverse outer [] [] tbl.reverse [] [])) := by
  have h0 := drain_run (src := WStk.kbk) (self := WLbl.g18) (cont := WLbl.gdp) rfl sms.reverse w
    (wska [] sms.reverse prev sms.reverse (WSym.rmark :: outer) [] [] tbl.reverse [] []) rfl
  simp only [wska_kbk, List.length_reverse] at h0
  have hd := step_gdp_rmark { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] prev sms.reverse (WSym.rmark :: outer) [] [] tbl.reverse [] []) outer
    (wska_at_cand ..)
  rw [wska_cand] at hd
  have hcount : sms.length + 1 + 1 = sms.length + 2 := by omega
  exact ⟨_, hcount ▸ RunsTo.trans h0 (RunsTo.one hd)⟩

/-! ## The bound a letter is charged at

A letter is charged at the caps the word driver carries — the widest serialized layer and the
longest encoded letter — rather than at the actual sizes of the layer in hand and the letter
being read. Each of these is a monotone step down the same bound chain. -/

theorem entryStepBound_mono_SL {W NB SL SL' SM SA : Nat} (h : SL ≤ SL') :
    entryStepBound W NB SL SM SA ≤ entryStepBound W NB SL' SM SA := by
  have h1 := gatherJoinBound_mono (W := W) (le_refl NB) (le_refl W) h
  simp only [entryStepBound]
  omega

theorem entryBound_mono_SL {W NB SL SL' K : Nat} (h : SL ≤ SL') :
    entryBound W NB SL K ≤ entryBound W NB SL' K := by
  have h1 : K * entryStepBound W NB SL (K * (W + 1)) (2 ^ W * (W + 1))
      ≤ K * entryStepBound W NB SL' (K * (W + 1)) (2 ^ W * (W + 1)) :=
    Nat.mul_le_mul_left _ (entryStepBound_mono_SL h)
  simp only [entryBound]
  omega

theorem layerStepBound_mono_SL {W NB SL SL' SQ K : Nat} (h : SL ≤ SL') :
    layerStepBound W NB SL SQ K ≤ layerStepBound W NB SL' SQ K := by
  have h1 := entryBound_mono_SL (W := W) (NB := NB) (K := K) h
  simp only [layerStepBound]
  omega

theorem layerBound_mono_SL {W NB SL SL' SQ K N : Nat} (h : SL ≤ SL') :
    layerBound W NB SL SQ K N ≤ layerBound W NB SL' SQ K N := by
  have h1 : N * layerStepBound W NB SL SQ K ≤ N * layerStepBound W NB SL' SQ K :=
    Nat.mul_le_mul_left _ (layerStepBound_mono_SL h)
  simp only [layerBound]
  omega

theorem seqStepBound_mono_LT {W NT ST SM SS KQ WG N SL STL M LT LT' SLM : Nat}
    (h : LT ≤ LT') :
    seqStepBound W NT ST SM SS KQ WG N SL STL M LT SLM
      ≤ seqStepBound W NT ST SM SS KQ WG N SL STL M LT' SLM := by
  simp only [seqStepBound]
  omega

theorem letterBound_mono {W NT ST SM SS KQ WG N SL STL M LT LT' SLM SQ SP SP' NB K : Nat}
    (hLT : LT ≤ LT') (hSP : SP ≤ SP') :
    letterBound W NT ST SM SS KQ WG N SL STL M LT SLM SQ SP NB K
      ≤ letterBound W NT ST SM SS KQ WG N SL STL M LT' SLM SQ SP' NB K := by
  have h1 : W * seqStepBound W NT ST SM SS KQ WG N SL STL M LT SLM
      ≤ W * seqStepBound W NT ST SM SS KQ WG N SL STL M LT' SLM :=
    Nat.mul_le_mul_left _ (seqStepBound_mono_LT hLT)
  have h2 := layerBound_mono_SL (W := W) (NB := NB) (SQ := SQ) (K := K) (N := W) hSP
  simp only [letterBound, seqFinishBound, seqHandoffBound]
  omega

/-! ## The whole replacement word, one letter at a time

The loop is the machine's own: each turn ends in a letter run, and the letter run's exit comes
back to the word driver's first label. The layer the turn computed becomes the next turn's
previous layer, and the spent one is discarded — so the machine holds one layer at a time, not
one per letter, and no intermediate layer is ever precomputed or moved from outside.

The letters are consumed in frame order, so the table the machine ends with is the one the
dynamic program gives the **reversed** consumed list — which is what `leadTable` is. -/

theorem word_loop (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ) :
    ∀ (cs : List Nat) (stores : List (List (List Bool)))
      (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (tab : Obligation.Table (Nat ⊕ Nat))
      (sp outer : List WSym) (w : WSt),
      stores.length = states.length → LayerOK states stores (2 ^ states.length) →
      (∀ ms ∈ stores, ms.Nodup) → LayerDen states stores ent →
      (∀ q ∈ states, ∀ T, T ∈ ent q ↔ T ∈ Obligation.tableLookup tab q) →
      (layerSyms stores).length ≤ SP → sp.length ≤ SP →
      states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP →
      (letterStore cs).length ≤ SW →
      (∀ γ ∈ cs, (encNat γ).length ≤ LT
        ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
            ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length
                ≤ STL
            ∧ (Obligation.edgesFrom A q γ).length ≤ ME
            ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
            ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
                ∧ (encListWith encState e.targets).length ≤ ST
                ∧ (stateStore e.targets).length ≤ SS))
        ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
        ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
            e.targets = Saturation.canon states e.targets)
        ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) →
      ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
        j ≤ cs.length * wordStepBound states.length NT ST (stateStore states).length SS KQ WG
              (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
              (2 ^ states.length) K SW
            + wordPreBound (stateStore states).length (edgeStore A.edges).length SP ∧
        RunsTo wProgram j
          (wcfg .g0 w (wska [] [] (layerSyms stores) sp
            (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
              :: (letterStore cs ++ WSym.ssep :: outer))) [] [] [] [] []))
          (wcfg .g18 w' (wska [] (stateStore states).reverse (layerSyms out)
            (stateStore states).reverse outer [] [] (edgeStore A.edges).reverse [] [])) ∧
        out.length = states.length ∧
        LayerDen states out (Obligation.tableLookup
          (cs.foldl (fun t γ => Obligation.layer states A t γ) tab)) ∧
        LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
        (layerSyms out).length
          ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  intro cs
  induction cs with
  | nil =>
    intro stores ent tab sp outer w hlenS hok hndS hden hequiv hSPs hsp hSPcap _ _
    -- no letter left: the layer in hand is the answer
    have h0 := drain_run (src := WStk.sbk) (self := WLbl.g0) (cont := WLbl.g1) rfl sp w
      (wska [] [] (layerSyms stores) sp
        (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
          :: (letterStore [] ++ WSym.ssep :: outer))) [] [] [] [] []) rfl
    simp only [wska_sbk, letterStore, List.map_nil, storeSyms, List.flatMap_nil,
      List.nil_append] at h0
    obtain ⟨w1, h1⟩ := scanStore2_run (src := WStk.cand) (d1 := WStk.kbk) (d2 := WStk.sbk)
      (self := WLbl.g1) (cont := WLbl.g2) rfl (by decide) (by decide) (by decide)
      (stateStore states) (storeSyms_no_ssep _)
      (edgeStore A.edges ++ WSym.esep :: WSym.ssep :: outer)
      { sym := none, eq := w.eq, hit := w.hit }
      (wska [] [] (layerSyms stores) []
        (stateStore states ++ WSym.ssep
          :: (edgeStore A.edges ++ WSym.esep :: WSym.ssep :: outer)) [] [] [] [] []) rfl
    simp only [wska_at_kbk, wska_at_sbk, wska_cand, wska_kbk, wska_sbk, List.append_nil] at h1
    obtain ⟨w2, h2⟩ := scanSeq_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.g2)
      (cont := WLbl.g3) rfl (by decide) (edgeStore A.edges) (storeSyms_no_esep _)
      (WSym.ssep :: outer) w1
      (wska [] (stateStore states).reverse (layerSyms stores) (stateStore states).reverse
        (edgeStore A.edges ++ WSym.esep :: WSym.ssep :: outer) [] [] [] [] []) rfl
    simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h2
    have h3 := step_scanRecS_ssep (L := WLbl.g3) (src := WStk.cand) (dst := WStk.npre)
      (self := WLbl.g3) (cont := WLbl.g4) (done := WLbl.g18) rfl w2
      (wska [] (stateStore states).reverse (layerSyms stores) (stateStore states).reverse
        (WSym.ssep :: outer) [] [] (edgeStore A.edges).reverse [] []) outer
      (wska_at_cand ..)
    rw [wska_cand] at h3
    have hsize : (layerSyms stores).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
      have hw : ∀ ms ∈ stores, ms.length ≤ 2 ^ states.length
          ∧ ∀ b ∈ ms, b.length ≤ states.length := by
        intro ms hms
        obtain ⟨hmk, hcap⟩ := hok ms hms
        refine ⟨hcap, ?_⟩
        intro b hb
        obtain ⟨T, hT⟩ := hmk b hb
        rw [hT, maskFor_length]
      have h := layerSyms_length_le states.length (2 ^ states.length) stores hw
      rw [hlenS] at h
      exact h
    have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans h0 h1) h2) (RunsTo.one h3)
    refine ⟨_, _, stores, ?_, hchain, hlenS, ?_, hok, ?_, hsize⟩
    · simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, wordPreBound]
      omega
    · rw [LayerDen] at hden ⊢
      refine layerDen_congr states _ _ states stores ?_ hden
      intro q hq T
      exact hequiv q hq T
    · exact hndS
  | cons γ cs ih =>
    intro stores ent tab sp outer w hlenS hok hndS hden hequiv hSPs hsp hSPcap hSW hcs
    obtain ⟨hLT, hq, hSQ, hcan, hK⟩ := hcs γ (List.mem_cons_self ..)
    -- the frame rebuilt for this letter
    rw [show letterStore (γ :: cs) = recSyms (encNat γ) ++ letterStore cs from by
      rw [letterStore, List.map_cons, storeSyms_cons, letterStore]]
    obtain ⟨w1, h1⟩ := wordStep_run (stateStore states) (edgeStore A.edges) (layerSyms stores)
      sp (letterStore cs) outer γ w (storeSyms_no_ssep _) (storeSyms_no_esep _)
      (storeSyms_no_ssep _)
    -- this letter's whole run, which comes back to the driver
    obtain ⟨j2, w2, out1, hj2, h2, hlen1, hsem1, hok1, hnd1, hsz1⟩ :=
      letter_cont states A stores ent γ NT ST SS KQ WG STL ME SLM SQ (2 ^ states.length) K
        (WSym.esep :: (letterStore cs ++ WSym.ssep :: outer)) w1 hW hKQ hq hSQ hlenS hok hden
        hcan hK
    -- and the rest of the word
    obtain ⟨j3, w3, out, hj3, h3, hlen, hsem, hok', hnd, hsz⟩ :=
      ih out1 (fun q => ((Obligation.edgesFrom A q γ).flatMap fun e =>
          Obligation.joinAll states ent e.targets (Obligation.joinStart states)).dedup)
        (Obligation.layer states A tab γ) (layerSyms stores).reverse outer w2 hlen1 hok1 hnd1
        hsem1
        (by
          intro q hq' T
          rw [List.mem_dedup, List.mem_flatMap, layer_entry_eq states A tab γ q hq',
            List.mem_dedup, List.mem_flatMap]
          have hiff : ∀ e ∈ Obligation.edgesFrom A q γ,
              (T ∈ Obligation.joinAll states ent e.targets (Obligation.joinStart states)
                ↔ T ∈ Obligation.joinAll states (Obligation.tableLookup tab) e.targets
                    (Obligation.joinStart states)) := by
            intro e he
            refine joinAll_fun_congr states ent (Obligation.tableLookup tab) e.targets ?_ _ T
            intro p hp U
            have hsub : p ∈ states := by
              have hc := hcan q hq' e he
              rw [hc, Saturation.canon, List.mem_filter] at hp
              exact hp.1
            exact hequiv p hsub U
          constructor
          · intro hex
            obtain ⟨e, he, hT⟩ := hex
            exact ⟨e, he, (hiff e he).1 hT⟩
          · intro hex
            obtain ⟨e, he, hT⟩ := hex
            exact ⟨e, he, (hiff e he).2 hT⟩)
        (by omega) (by rw [List.length_reverse]; omega) hSPcap
        (by
          rw [letterStore, List.map_cons, storeSyms_cons] at hSW
          simp only [letterStore, List.length_append] at hSW ⊢
          omega)
        (fun p hp => hcs p (List.mem_cons_of_mem γ hp))
    have hSWcs : (letterStore cs).length ≤ SW := by
      rw [letterStore, List.map_cons, storeSyms_cons] at hSW
      simp only [letterStore, List.length_append] at hSW ⊢
      omega
    have hmono := letterBound_mono (W := states.length) (NT := NT) (ST := ST)
      (SM := (stateStore states).length) (SS := SS) (KQ := KQ) (WG := WG)
      (N := (A.edges.map encEdge).length) (SL := (edgeStore A.edges).length) (STL := STL)
      (M := ME) (SLM := SLM) (SQ := SQ) (NB := 2 ^ states.length) (K := K) hLT hSPs
    refine ⟨_, _, out, ?_, RunsTo.trans (RunsTo.trans h1 h2) h3, hlen, ?_, hok', hnd, hsz⟩
    · simp only [List.length_cons, Nat.succ_mul, wordStepBound] at hj3 ⊢
      omega
    · simpa only [List.foldl_cons] using hsem

/-! ## The dynamic program's own order

`Obligation.leadTable` reads the word **right to left**: `leadTable (γ :: w)` is one layer over
`leadTable w`. The machine consumes the framed word front to back, so the table it ends with is
the one the dynamic program gives the **reversed** consumed list. The framed word is therefore
the replacement word last letter first — which is the order the dynamic program reads it, and the
convention a query reader would hand it over in; turning a canonically encoded word around on the
frame is a record-wise double pass that is **not** built here. -/

theorem leadTable_foldl_append (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat) :
    ∀ (cs u : List Nat), Obligation.leadTable states A (cs.reverse ++ u)
      = cs.foldl (fun t γ => Obligation.layer states A t γ)
          (Obligation.leadTable states A u) := by
  intro cs
  induction cs with
  | nil => intro u; rfl
  | cons γ cs ih =>
    intro u
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ih (γ :: u),
      List.foldl_cons]
    rfl

theorem leadTable_foldl (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (cs : List Nat) :
    Obligation.leadTable states A cs.reverse
      = cs.foldl (fun t γ => Obligation.layer states A t γ) (Obligation.baseTable states) := by
  have h := leadTable_foldl_append states A cs []
  rw [List.append_nil] at h
  exact h

/-! ## The replacement word, as one machine run

From the declaration records, the frozen encoded edge store, a **given serialized base layer**
and the framed encoded word — with no edge masks, no precomputed intermediate layer and nothing
dispatched from Lean — to the layer the whole word leads to, with the frozen edge store and the
outer frame handed back. -/

theorem word_pre_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (cs : List Nat)
    (stores : List (List (List Bool))) (tab : Obligation.Table (Nat ⊕ Nat))
    (outer : List WSym) (w : WSt)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hlenS : stores.length = states.length)
    (hok : LayerOK states stores (2 ^ states.length)) (hndS : ∀ ms ∈ stores, ms.Nodup)
    (hden : LayerDen states stores (Obligation.tableLookup tab))
    (hSPs : (layerSyms stores).length ≤ SP)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore cs).length ≤ SW)
    (hcs : ∀ γ ∈ cs, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ cs.length * wordStepBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW
          + wordPreBound (stateStore states).length (edgeStore A.edges).length SP ∧
      RunsTo wProgram j
        (wcfg .g0 w (wska [] [] (layerSyms stores) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (letterStore cs ++ WSym.ssep :: outer))) [] [] [] [] []))
        (wcfg .g18 w' (wska [] (stateStore states).reverse (layerSyms out)
          (stateStore states).reverse outer [] [] (edgeStore A.edges).reverse [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup
        (cs.foldl (fun t γ => Obligation.layer states A t γ) tab)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  obtain ⟨j, w', out, hj, hrun, hlen, hsem, hok', hnd, hsz⟩ :=
    word_loop states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW hW hKQ cs stores
      (Obligation.tableLookup tab) tab [] outer w hlenS hok hndS hden
      (fun q _ T => Iff.rfl) hSPs (by simp) hSPcap hSW hcs
  exact ⟨j, w', out, hj, hrun, hlen, hsem, hok', hnd, hsz⟩

theorem word_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (cs : List Nat)
    (stores : List (List (List Bool))) (tab : Obligation.Table (Nat ⊕ Nat))
    (outer : List WSym) (w : WSt)
    (houter : ∀ x ∈ outer.head?, x ≠ WSym.rmark ∧ x ≠ WSym.zmark)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hlenS : stores.length = states.length)
    (hok : LayerOK states stores (2 ^ states.length)) (hndS : ∀ ms ∈ stores, ms.Nodup)
    (hden : LayerDen states stores (Obligation.tableLookup tab))
    (hSPs : (layerSyms stores).length ≤ SP)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore cs).length ≤ SW)
    (hcs : ∀ γ ∈ cs, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ wordBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW cs.length ∧
      RunsTo wProgram j
        (wcfg .g0 w (wska [] [] (layerSyms stores) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (letterStore cs ++ WSym.ssep :: outer))) [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ outer))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup
        (cs.foldl (fun t γ => Obligation.layer states A t γ) tab)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  obtain ⟨j, w1, out, hj, hrun, hlen, hsem, hok', hnd, hsz⟩ :=
    word_pre_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW cs stores tab outer w
      hW hKQ hlenS hok hndS hden hSPs hSPcap hSW hcs
  obtain ⟨w2, hfin⟩ := wordFinish_run (stateStore states) (edgeStore A.edges) (layerSyms out)
    outer w1 houter
  refine ⟨j + (2 * (stateStore states).length + (edgeStore A.edges).length + 6), w2, out, ?_,
    RunsTo.trans hrun hfin, hlen, hsem, hok', hnd, hsz⟩
  simp only [wordBound, wordFinishBound, wordPreBound] at hj ⊢
  omega
/-- **And against `Obligation.leadTable`.** With the word framed last letter first and a base
layer that denotes `Obligation.baseTable`, the layer the machine halts with has, at every
declaration, exactly the obligation sets the dynamic program gives that declaration for the whole
word — pointwise, in any order, which is `LayerDen`. -/
theorem word_leadTable (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (word : List Nat)
    (stores : List (List (List Bool))) (outer : List WSym) (w : WSt)
    (houter : ∀ x ∈ outer.head?, x ≠ WSym.rmark ∧ x ≠ WSym.zmark)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hlenS : stores.length = states.length)
    (hok : LayerOK states stores (2 ^ states.length)) (hndS : ∀ ms ∈ stores, ms.Nodup)
    (hden : LayerDen states stores (Obligation.tableLookup (Obligation.baseTable states)))
    (hSPs : (layerSyms stores).length ≤ SP)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hSW : (letterStore word.reverse).length ≤ SW)
    (hcs : ∀ γ ∈ word, (encNat γ).length ≤ LT
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ WG ∧ (encState q).length ≤ KQ
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length ≤ STL
          ∧ (Obligation.edgesFrom A q γ).length ≤ ME
          ∧ (storeSyms ((edgeMasks states A q γ).map maskToks)).length ≤ SLM
          ∧ (∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
              ∧ (encListWith encState e.targets).length ≤ ST
              ∧ (stateStore e.targets).length ≤ SS))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states A q γ)).length ≤ SQ
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom A q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom A q γ).length ≤ K)) :
    ∃ (j : Nat) (w' : WSt) (out : List (List (List Bool))),
      j ≤ wordBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW word.length ∧
      RunsTo wProgram j
        (wcfg .g0 w (wska [] [] (layerSyms stores) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (letterStore word.reverse ++ WSym.ssep :: outer))) [] [] [] [] []))
        (whlt w' (wska [] [] (layerSyms out) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ outer))
          [] [] [] [] [])) ∧
      out.length = states.length ∧
      LayerDen states out (Obligation.tableLookup (Obligation.leadTable states A word)) ∧
      LayerOK states out (2 ^ states.length) ∧ (∀ ms ∈ out, ms.Nodup) ∧
      (layerSyms out).length
        ≤ states.length * (2 ^ states.length * (states.length + 1) + 1) := by
  obtain ⟨j, w', out, hj, hrun, hlen, hsem, hok', hnd, hsz⟩ :=
    word_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW word.reverse stores
      (Obligation.baseTable states) outer w houter hW hKQ hlenS hok hndS hden hSPs hSPcap hSW
      (fun γ hγ => hcs γ (List.mem_reverse.1 hγ))
  rw [List.length_reverse] at hj
  rw [← leadTable_foldl states A word.reverse, List.reverse_reverse] at hsem
  exact ⟨j, w', out, hj, hrun, hlen, hsem, hok', hnd, hsz⟩

end Silmaril.Proofs.Computability.Pds.Store
