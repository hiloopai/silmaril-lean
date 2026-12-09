module

public import Silmaril.Proofs.Computability.Pds.Store.Accept

/-!
# The word run, coupled to the acceptance decision

The word machinery builds a **suffix table**: one slot per declared state, holding as masks the
obligation sets that reading the initial stack word leads to. The acceptance pass decides *one*
slot. This module is the join: on the machine, from the canonical encoded initial control tag, it
selects the initial state's slot out of the serialized table and hands it to the acceptance pass.

Nothing about the slot is computed in Lean. The selection is **keyed**: the same mask writer the
edge machinery uses writes the one-state mask of the tag against the declaration records — so
`inl 1` and `inr 1` are told apart by their encodings, not by an index — and the selection scan
then walks the serialized layer, keeping the store whose bit that mask sets and dropping the
others. The surviving store's records are laid where the acceptance pass reads its entry, with the
final-state declarations on the store stack, a second copy of the declaration records on the frame
and the trailer untouched below.
-/

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Obligation
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## What the selection keeps

`selectStores` is the repository's own gather selection; `selSyms` is what it looks like
serialized. For a duplicate-free declaration list, the mask of a single declaration selects
exactly that declaration's slot. -/

theorem selectStores_cons_true (bs : List Bool) (ms : List (List Bool))
    (sts : List (List (List Bool))) :
    selectStores (true :: bs) (ms :: sts) = ms :: selectStores bs sts := rfl

theorem selectStores_cons_false (bs : List Bool) (ms : List (List Bool))
    (sts : List (List (List Bool))) :
    selectStores (false :: bs) (ms :: sts) = selectStores bs sts := rfl

theorem maskFor_cons_eq (q : Nat ⊕ Nat) (qs T : List (Nat ⊕ Nat)) :
    maskFor (q :: qs) T = decide (q ∈ T) :: maskFor qs T := rfl

theorem selectStores_eq_nil_of_not_mem (q0 : Nat ⊕ Nat) :
    ∀ (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool))), q0 ∉ states →
      selectStores (maskFor states [q0]) stores = [] := by
  intro states
  induction states with
  | nil => intro stores _; cases stores <;> rfl
  | cons q qs ih =>
    intro stores hq
    cases stores with
    | nil => rfl
    | cons ms rest =>
      have hb : decide (q ∈ [q0]) = false := by
        simp only [List.mem_singleton, decide_eq_false_iff_not]
        exact fun h => hq (by rw [h]; exact List.mem_cons_self ..)
      rw [maskFor_cons_eq, hb, selectStores_cons_false]
      exact ih rest (fun h => hq (List.mem_cons_of_mem _ h))

/-- **The initial state's slot, selected by its own tag.** The mask of the one declaration the
query starts from selects exactly one store, and that store is the one the declaration list pairs
it with — which is the pairing `LayerDen` speaks of. -/
theorem selectStores_maskFor_single (q0 : Nat ⊕ Nat) :
    ∀ (states : List (Nat ⊕ Nat)) (stores : List (List (List Bool))),
      stores.length = states.length → states.Nodup → q0 ∈ states →
      ∃ ms, selectStores (maskFor states [q0]) stores = [ms] ∧ (q0, ms) ∈ states.zip stores := by
  intro states
  induction states with
  | nil => intro _ _ _ hq; simp at hq
  | cons q qs ih =>
    intro stores hlen hnd hq
    cases stores with
    | nil => simp at hlen
    | cons ms rest =>
      rw [List.nodup_cons] at hnd
      by_cases hqq : q = q0
      · subst hqq
        have hb : decide (q ∈ [q]) = true := by simp
        refine ⟨ms, ?_, ?_⟩
        · rw [maskFor_cons_eq, hb, selectStores_cons_true,
            selectStores_eq_nil_of_not_mem q qs rest hnd.1]
        · rw [List.zip_cons_cons]
          exact List.mem_cons_self ..
      · have hb : decide (q ∈ [q0]) = false := by
          simp only [List.mem_singleton, decide_eq_false_iff_not]
          exact hqq
        have hq' : q0 ∈ qs := by
          rcases List.mem_cons.1 hq with h | h
          · exact absurd h.symm hqq
          · exact h
        obtain ⟨ms', hsel, hzip⟩ := ih rest (by simpa using hlen) hnd.2 hq'
        refine ⟨ms', ?_, ?_⟩
        · rw [maskFor_cons_eq, hb, selectStores_cons_false, hsel]
        · rw [List.zip_cons_cons]
          exact List.mem_cons_of_mem _ hzip

theorem selSyms_nil (bits : List Bool) : selSyms bits [] = [] := by
  cases bits <;> rfl

theorem selSyms_cons_true (bs : List Bool) (ms : List (List Bool))
    (sts : List (List (List Bool))) :
    selSyms (true :: bs) (ms :: sts) = storeSyms (ms.map maskToks) ++ selSyms bs sts := by
  rw [selSyms, selectStores_cons_true, List.flatMap_cons, ← selSyms]

theorem selSyms_cons_false (bs : List Bool) (ms : List (List Bool))
    (sts : List (List (List Bool))) :
    selSyms (false :: bs) (ms :: sts) = selSyms bs sts := by
  rw [selSyms, selectStores_cons_false, ← selSyms]

/-- The selection never grows: a slot's records are part of the serialized layer. -/
theorem selSyms_length_le :
    ∀ (bits : List Bool) (stores : List (List (List Bool))),
      (selSyms bits stores).length ≤ (layerSyms stores).length := by
  intro bits
  induction bits with
  | nil => intro stores; rw [selSyms, selectStores]; simp
  | cons b bs ih =>
    intro stores
    cases stores with
    | nil => rw [selSyms_nil]; simp
    | cons ms sts =>
      rw [layerSyms_cons, List.length_append, List.length_cons]
      cases b with
      | true =>
        rw [selSyms_cons_true, List.length_append]
        have := ih sts
        omega
      | false =>
        rw [selSyms_cons_false]
        have := ih sts
        omega

/-! ## The coupling's own steps -/

/-- **The word run's finish, continued into the coupling**: the table it has just built is still
on the store stack, the declaration records are still parked, and the coupling's mark on the frame
says the query is not done. -/
theorem step_gdp_zmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.zmark :: xs) :
    TM2.step wProgram (wcfg .gdp w s)
      = some (wcfg .kz0 { w with sym := some WSym.zmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .gdp) w s) = _
  have hb : ((some WSym.zmark == some WSym.rmark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The mask writer's return, continued into the selection.** -/
theorem step_c8_zmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.zmark :: xs) :
    TM2.step wProgram (wcfg .c8 w s)
      = some (wcfg .kg0 { w with sym := some WSym.zmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .c8) w s) = _
  have hb : ((some WSym.zmark == some WSym.tmark) = false) := by decide
  have hb2 : ((some WSym.zmark == some WSym.nmark) = false) := by decide
  have hb3 : ((some WSym.zmark == some WSym.jmark) = false) := by decide
  have hb4 : ((some WSym.zmark == some WSym.amark) = false) := by decide
  have hb5 : ((some WSym.zmark == some WSym.ymark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, hb3, hb4, hb5, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The word run, finished into the coupling**: the parked declaration copy drained onto the
frame's own stack and the coupling's mark spent. -/
theorem wordFinish_couple (sms tbl prev rest : List WSym) (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (sms.length + 2)
        (wcfg .g18 w (wska [] sms.reverse prev sms.reverse (WSym.zmark :: rest) [] []
          tbl.reverse [] []))
        (wcfg .kz0 w' (wska [] [] prev sms.reverse rest [] [] tbl.reverse [] [])) := by
  have h0 := drain_run (src := WStk.kbk) (self := WLbl.g18) (cont := WLbl.gdp) rfl sms.reverse w
    (wska [] sms.reverse prev sms.reverse (WSym.zmark :: rest) [] [] tbl.reverse [] []) rfl
  simp only [wska_kbk, List.length_reverse] at h0
  have hd := step_gdp_zmark { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] prev sms.reverse (WSym.zmark :: rest) [] [] tbl.reverse [] []) rest
    (wska_at_cand ..)
  rw [wska_cand] at hd
  have hcount : sms.length + 1 + 1 = sms.length + 2 := by omega
  exact ⟨_, hcount ▸ RunsTo.trans h0 (RunsTo.one hd)⟩

/-- **The coupling's setup.** The frozen edge store is dropped — the answer does not need it
again — the encoded initial control tag is taken off the frame and laid on the store stack, where
the mask writer reads its target, and the suffix table is laid back on the frame, in order, above
a second copy of the declaration records, the final-state declarations and the trailer. What is
left is exactly the mask writer's own entry, with the coupling's mark for its return. -/
theorem couplePre_run (states q0s finals tbl trailer : List WSym) (lay : List WSym) (w : WSt)
    (hq0s : ∀ x ∈ q0s, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ tbl.length + 2 * q0s.length + 3 * states.length + 2 * lay.length + 10 ∧
      RunsTo wProgram j
        (wcfg .kz0 w (wska [] [] lay states.reverse
          (q0s ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] [] tbl.reverse [] []))
        (wcfg .c0 w' (wska [] [] q0s []
          (states ++ WSym.ssep :: WSym.zmark
            :: (lay ++ (states ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)))) [] [] [] []
          [])) := by
  have h0 := drain_run (src := WStk.obk) (self := WLbl.kz0) (cont := WLbl.kz1) rfl tbl.reverse w
    (wska [] [] lay states.reverse (q0s ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] []
      tbl.reverse [] []) rfl
  simp only [wska_obk, List.length_reverse] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.npre) (self := WLbl.kz1)
    (cont := WLbl.kz2) rfl (by decide) q0s hq0s (finals ++ WSym.ssep :: trailer)
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] lay states.reverse (q0s ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] []
      [] [] []) rfl
  simp only [wska_at_npre, wska_cand, wska_npre, List.append_nil] at h1
  have h2 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.kz2) (L' := WLbl.kz3) rfl w1
    (wska [] [] lay states.reverse (finals ++ WSym.ssep :: trailer) [] [] [] q0s.reverse [])
  simp only [wska_at_cand, wska_cand] at h2
  have h3 := xfer2_run (src := WStk.sbk) (d1 := WStk.cand) (d2 := WStk.kbk) (self := WLbl.kz3)
    (cont := WLbl.kz4) (upd := fun w => { w with sym := none }) rfl (by decide) (by decide)
    (by decide) states.reverse w1
    (wska [] [] lay states.reverse (WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] [] []
      q0s.reverse []) rfl
  simp only [wska_at_cand, wska_at_kbk, wska_sbk, wska_cand, wska_kbk,
    List.reverse_reverse, List.length_reverse, List.append_nil] at h3
  have h5 := xfer_run (src := WStk.str) (dst := WStk.pbk) (self := WLbl.kz4) (cont := WLbl.kz5)
    (upd := fun w => { w with sym := none }) rfl (by decide) lay
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] states lay [] (states ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer))
      [] [] [] q0s.reverse []) rfl
  simp only [wska_at_pbk, wska_str, wska_pbk, List.append_nil] at h5
  have h6 := xfer_run (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.kz5) (cont := WLbl.kz6)
    (upd := fun w => { w with sym := none }) rfl (by decide) lay.reverse
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] states [] [] (states ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer))
      [] [] [] q0s.reverse lay.reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h6
  have h7 := step_push2 (k := WStk.cand) (x := WSym.zmark) (y := WSym.ssep) (L := WLbl.kz6)
    (L' := WLbl.kz7) rfl { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] states [] [] (lay ++ (states ++ WSym.ssep
      :: (finals ++ WSym.ssep :: trailer))) [] [] [] q0s.reverse [])
  simp only [wska_at_cand, wska_cand] at h7
  have h8 := xfer_run (src := WStk.kbk) (dst := WStk.sbk) (self := WLbl.kz7) (cont := WLbl.kz8)
    (upd := fun w => { w with sym := none }) rfl (by decide) states
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] states [] [] (WSym.ssep :: WSym.zmark :: (lay ++ (states ++ WSym.ssep
      :: (finals ++ WSym.ssep :: trailer)))) [] [] [] q0s.reverse []) rfl
  simp only [wska_at_sbk, wska_kbk, wska_sbk, List.append_nil] at h8
  have h9 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.kz8) (cont := WLbl.kz9)
    (upd := fun w => { w with sym := none }) rfl (by decide) states.reverse
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] [] states.reverse (WSym.ssep :: WSym.zmark :: (lay ++ (states ++ WSym.ssep
      :: (finals ++ WSym.ssep :: trailer)))) [] [] [] q0s.reverse []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h9
  have h10 := xfer_run (src := WStk.npre) (dst := WStk.str) (self := WLbl.kz9) (cont := WLbl.c0)
    (upd := fun w => { w with sym := none }) rfl (by decide) q0s.reverse
    { sym := none, eq := w1.eq, hit := w1.hit }
    (wska [] [] [] [] (states ++ WSym.ssep :: WSym.zmark :: (lay ++ (states ++ WSym.ssep
      :: (finals ++ WSym.ssep :: trailer)))) [] [] [] q0s.reverse []) rfl
  simp only [wska_at_str, wska_npre, wska_str, List.reverse_reverse,
    List.length_reverse, List.append_nil] at h10
  have c1 := RunsTo.trans h0 h1
  have c2 := RunsTo.trans c1 (RunsTo.one h2)
  have c3 := RunsTo.trans c2 h3
  have c5 := RunsTo.trans c3 h5
  have c6 := RunsTo.trans c5 h6
  have c7 := RunsTo.trans c6 (RunsTo.one h7)
  have c8 := RunsTo.trans c7 h8
  have c9 := RunsTo.trans c8 h9
  refine ⟨_, _, ?_, RunsTo.trans c9 h10⟩
  omega

/-- **The key mask, written from the encoded initial control tag** — the same mask writer the
edge machinery uses, dispatched into the selection. The tag is compared as a record, so two
declarations with the same index and different tags are told apart. -/
theorem maskZ_run (states tgt : List (Nat ⊕ Nat)) (KQ : Nat) (rest : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore tgt).length KQ tgt.length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore tgt) []
          (stateStore states ++ WSym.ssep :: WSym.zmark :: rest) [] [] [] [] []))
        (wcfg .kg0 w' (wska [] [] (stateStore tgt) [] rest []
          (maskSyms (maskFor states tgt) ++ [WSym.sep]) [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := bits_run tgt KQ states (WSym.zmark :: rest) [] w hKQ
  simp only [List.append_nil] at h1
  have h2 := step_pushc (k := WStk.out) (x := WSym.sep) (L := WLbl.c5) (L' := WLbl.c7) rfl w1
    (wska [] [] (stateStore tgt) [] (WSym.zmark :: rest)
      (maskSyms (maskFor states tgt)).reverse [] [] [] [])
  simp only [wska_at_out, wska_out] at h2
  obtain ⟨w3, h3⟩ := scanSeq_run_end (src := WStk.cbk) (dst := WStk.out) (self := WLbl.c7)
    (cont := WLbl.c8) rfl (by decide) (maskSyms (maskFor states tgt)).reverse
    (by
      intro x hx
      exact maskSyms_no_esep _ x (List.mem_reverse.1 hx))
    w1
    (wska [] [] (stateStore tgt) [] (WSym.zmark :: rest)
      (maskSyms (maskFor states tgt)).reverse [WSym.sep] [] [] []) rfl
  simp only [wska_at_out, wska_cbk, wska_out, List.reverse_reverse] at h3
  have h4 := step_c8_zmark { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] (stateStore tgt) [] (WSym.zmark :: rest) []
      (maskSyms (maskFor states tgt) ++ [WSym.sep]) [] [] []) rest (wska_at_cand ..)
  rw [wska_cand] at h4
  have c1 := RunsTo.trans h1 (RunsTo.one h2)
  have c2 := RunsTo.trans c1 h3
  refine ⟨_, _, ?_, RunsTo.trans c2 (RunsTo.one h4)⟩
  have hml : (maskSyms (maskFor states tgt)).reverse.length = states.length := by
    rw [List.length_reverse, maskSyms_eq, List.length_map, maskFor, List.length_map]
  simp only [maskBound, hml]
  omega

/-! ## The keyed selection -/

theorem step_kg4_nil (w : WSt) (s : WStk → List WSym) (h : s .key = []) :
    TM2.step wProgram (wcfg .kg4 w s) = some (wcfg .kg7 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .kg4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil, Option.isNone_none,
    Bool.cond_true]
  rw [upd_self h]
  rfl

theorem step_kg4_set (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .key = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg .kg4 w s)
      = some (wcfg .kg5 { w with sym := some (WSym.tok Tok.s) }
          (Function.update s .key xs)) := by
  show some (TM2.stepAux (wProgram .kg4) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

theorem step_kg4_clear (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .key = x :: xs) (hx : x ≠ WSym.tok Tok.s) :
    TM2.step wProgram (wcfg .kg4 w s)
      = some (wcfg .kg6 { w with sym := some x } (Function.update s .key xs)) := by
  show some (TM2.stepAux (wProgram .kg4) w s) = _
  have hb : ((some x == some (WSym.tok Tok.s)) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb]
  rfl

theorem bitSym_eq_tok_s_iff (b : Bool) : bitSym b = WSym.tok Tok.s ↔ b = true := by
  cases b <;> simp only [bitSym, WSym.tok.injEq] <;> decide

/-- **The selection scan.** One bit of the key mask a store of the serialized layer: the store a
set bit names is kept on the output stack, in order, and the stores the clear bits name are
dropped. The scan stops when the mask runs out, which — the mask having one bit per declaration
and the layer one store per declaration — is exactly where the layer ends. -/
theorem kgSel_run :
    ∀ (bits : List Bool) (stores : List (List (List Bool))), bits.length = stores.length →
      ∀ (rest sel drp : List WSym) (w : WSt),
      ∃ (j : Nat) (w' : WSt) (drp' : List WSym),
        j ≤ coupleSelBound (layerSyms stores).length stores.length ∧
        drp'.length ≤ (layerSyms stores).length + drp.length ∧
        RunsTo wProgram j
          (wcfg .kg4 w (wska (maskSyms bits) [] [] [] (layerSyms stores ++ rest) [] sel [] []
            drp))
          (wcfg .kg7 w' (wska [] [] [] [] rest [] ((selSyms bits stores).reverse ++ sel) [] []
            drp')) := by
  intro bits
  induction bits with
  | nil =>
    intro stores hlen rest sel drp w
    cases stores with
    | nil =>
      have hk : maskSyms ([] : List Bool) = [] := rfl
      refine ⟨1, { w with sym := none }, drp, ?_, ?_, ?_⟩
      · simp only [coupleSelBound]
        omega
      · omega
      · have h := step_kg4_nil w (wska [] [] [] [] (layerSyms [] ++ rest) [] sel [] []
          drp) (by rw [wska_at_key])
        rw [selSyms, selectStores, hk]
        simpa only [layerSyms_nil, List.nil_append, List.flatMap_nil, List.reverse_nil,
          List.nil_append] using RunsTo.one h
    | cons ms sts => simp at hlen
  | cons b bs ih =>
    intro stores hlen rest sel drp w
    cases stores with
    | nil => simp at hlen
    | cons ms sts =>
      have hlen' : bs.length = sts.length := by simpa using hlen
      have hgroup : ∀ x ∈ storeSyms (ms.map maskToks), x ≠ WSym.ssep := storeSyms_no_ssep _
      cases b with
      | true =>
        have h0 := step_kg4_set w (wska (maskSyms (true :: bs)) [] [] []
          (layerSyms (ms :: sts) ++ rest) [] sel [] [] drp) (maskSyms bs)
          (by rw [wska_at_key, maskSyms_cons]; rfl)
        rw [wska_key] at h0
        obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.out) (self := WLbl.kg5)
          (cont := WLbl.kg4) rfl (by decide) (storeSyms (ms.map maskToks)) hgroup
          (layerSyms sts ++ rest) { sym := some (WSym.tok Tok.s), eq := w.eq, hit := w.hit }
          (wska (maskSyms bs) [] [] [] (layerSyms (ms :: sts) ++ rest) [] sel [] [] drp)
          (by rw [wska_at_cand, layerSyms_cons]; simp)
        simp only [wska_at_out, wska_cand, wska_out] at h1
        obtain ⟨j2, w2, drp', hj2, hd2, h2⟩ := ih sts hlen' rest
          ((storeSyms (ms.map maskToks)).reverse ++ sel) drp w1
        refine ⟨1 + ((storeSyms (ms.map maskToks)).length + 1) + j2, w2, drp', ?_, ?_, ?_⟩
        · simp only [coupleSelBound, layerSyms_cons, List.length_append, List.length_cons] at hj2 ⊢
          omega
        · simp only [layerSyms_cons, List.length_append, List.length_cons] at hd2 ⊢
          omega
        · have c1 := RunsTo.trans (RunsTo.one h0) h1
          have c2 := RunsTo.trans c1 h2
          rw [selSyms_cons_true, List.reverse_append, List.append_assoc]
          exact c2
      | false =>
        have h0 := step_kg4_clear w (wska (maskSyms (false :: bs)) [] [] []
          (layerSyms (ms :: sts) ++ rest) [] sel [] [] drp) (bitSym false) (maskSyms bs)
          (by rw [wska_at_key, maskSyms_cons]) (by
            rw [ne_eq, bitSym_eq_tok_s_iff]
            exact Bool.false_ne_true)
        rw [wska_key] at h0
        obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.pbk) (self := WLbl.kg6)
          (cont := WLbl.kg4) rfl (by decide) (storeSyms (ms.map maskToks)) hgroup
          (layerSyms sts ++ rest) { sym := some (bitSym false), eq := w.eq, hit := w.hit }
          (wska (maskSyms bs) [] [] [] (layerSyms (ms :: sts) ++ rest) [] sel [] [] drp)
          (by rw [wska_at_cand, layerSyms_cons]; simp)
        simp only [wska_at_pbk, wska_cand, wska_pbk] at h1
        obtain ⟨j2, w2, drp', hj2, hd2, h2⟩ := ih sts hlen' rest sel
          ((storeSyms (ms.map maskToks)).reverse ++ drp) w1
        refine ⟨1 + ((storeSyms (ms.map maskToks)).length + 1) + j2, w2, drp', ?_, ?_, ?_⟩
        · simp only [coupleSelBound, layerSyms_cons, List.length_append, List.length_cons] at hj2 ⊢
          omega
        · simp only [layerSyms_cons, List.length_append, List.length_cons, List.length_reverse]
            at hd2 ⊢
          omega
        · have c1 := RunsTo.trans (RunsTo.one h0) h1
          have c2 := RunsTo.trans c1 h2
          rw [selSyms_cons_false]
          exact c2

/-! ## The selection's setup and the handoff -/

/-- **The key mask, laid on the key stack**: the spent tag dropped, the written mask turned
around so that its first bit is the first declaration's, and its record separator dropped. -/
theorem kgKey_run (tgt cand : List WSym) (m : List Bool) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ tgt.length + 2 * m.length + 5 ∧
      RunsTo wProgram j
        (wcfg .kg0 w (wska [] [] tgt [] cand [] (maskSyms m ++ [WSym.sep]) [] [] []))
        (wcfg .kg4 w' (wska (maskSyms m) [] [] [] cand [] [] [] [] [])) := by
  have h0 := drain_run (src := WStk.str) (self := WLbl.kg0) (cont := WLbl.kg1) rfl tgt w
    (wska [] [] tgt [] cand [] (maskSyms m ++ [WSym.sep]) [] [] []) rfl
  simp only [wska_str] at h0
  have h1 := xfer_run (src := WStk.out) (dst := WStk.npre) (self := WLbl.kg1) (cont := WLbl.kg2)
    (upd := fun w => { w with sym := none }) rfl (by decide) (maskSyms m ++ [WSym.sep])
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] [] [] cand [] (maskSyms m ++ [WSym.sep]) [] [] []) rfl
  simp only [wska_at_npre, wska_out, wska_npre, List.append_nil, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.length_append,
    List.length_singleton] at h1
  have h2 := step_pop_drop (src := WStk.npre) (self := WLbl.kg2) (cont := WLbl.kg3) rfl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] [] [] cand [] [] [] (WSym.sep :: (maskSyms m).reverse) []) WSym.sep
    (maskSyms m).reverse (wska_at_npre ..)
  rw [wska_npre] at h2
  have h3 := xfer_run (src := WStk.npre) (dst := WStk.key) (self := WLbl.kg3) (cont := WLbl.kg4)
    (upd := fun w => { w with sym := none }) rfl (by decide) (maskSyms m).reverse
    { sym := some WSym.sep, eq := w.eq, hit := w.hit }
    (wska [] [] [] [] cand [] [] [] (maskSyms m).reverse []) rfl
  simp only [wska_at_key, wska_npre, wska_key, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h3
  have hml : (maskSyms m).length = m.length := by
    simp only [maskSyms_eq, List.length_map]
  have c1 := RunsTo.trans h0 h1
  have c2 := RunsTo.trans c1 (RunsTo.one h2)
  refine ⟨_, _, ?_, RunsTo.trans c2 h3⟩
  rw [hml]
  omega

/-- **The handoff.** The dropped stores are discarded, the second declaration copy is parked, the
final-state declarations are laid on the store stack, and the selected slot, the acceptance mark
and the declaration records go back on the frame: this is the acceptance pass's own entry, with
the trailer untouched below it. -/
theorem kgPost_run (sms finals trailer sel drp : List WSym) (w : WSt)
    (hsms : ∀ x ∈ sms, x ≠ WSym.ssep) (hfinals : ∀ x ∈ finals, x ≠ WSym.ssep) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ drp.length + 2 * sms.length + 2 * finals.length + sel.length + 9 ∧
      RunsTo wProgram j
        (wcfg .kg7 w (wska [] [] [] []
          (sms ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] sel [] [] drp))
        (wcfg .c0 w' (wska [] [] finals []
          (sms ++ WSym.ssep :: WSym.ymark :: (sel.reverse ++ WSym.ssep :: trailer))
          [] [] [] [] [])) := by
  have h0 := drain_run (src := WStk.pbk) (self := WLbl.kg7) (cont := WLbl.kg8) rfl drp w
    (wska [] [] [] [] (sms ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] sel [] [] drp) rfl
  simp only [wska_pbk] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.kg8)
    (cont := WLbl.kg9) rfl (by decide) sms hsms (finals ++ WSym.ssep :: trailer)
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] [] [] (sms ++ WSym.ssep :: (finals ++ WSym.ssep :: trailer)) [] sel [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := scanStore_run (src := WStk.cand) (dst := WStk.npre) (self := WLbl.kg9)
    (cont := WLbl.kg10) rfl (by decide) finals hfinals trailer w1
    (wska [] [] [] sms.reverse (finals ++ WSym.ssep :: trailer) [] sel [] [] []) rfl
  simp only [wska_at_npre, wska_cand, wska_npre, List.append_nil] at h2
  have h3 := xfer_run (src := WStk.npre) (dst := WStk.str) (self := WLbl.kg10)
    (cont := WLbl.kg11) (upd := fun w => { w with sym := none }) rfl (by decide) finals.reverse w2
    (wska [] [] [] sms.reverse trailer [] sel [] finals.reverse []) rfl
  simp only [wska_at_str, wska_npre, wska_str, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h3
  have h4 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.kg11) (L' := WLbl.kg12) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] finals sms.reverse trailer [] sel [] [] [])
  simp only [wska_at_cand, wska_cand] at h4
  have h5 := xfer_run (src := WStk.out) (dst := WStk.cand) (self := WLbl.kg12)
    (cont := WLbl.kg13) (upd := fun w => { w with sym := none }) rfl (by decide) sel
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] finals sms.reverse (WSym.ssep :: trailer) [] sel [] [] []) rfl
  simp only [wska_at_cand, wska_out, wska_cand] at h5
  have h6 := step_pushc (k := WStk.cand) (x := WSym.ymark) (L := WLbl.kg13) (L' := WLbl.kg14) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] finals sms.reverse (sel.reverse ++ WSym.ssep :: trailer) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h6
  have h6b := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.kg14) (L' := WLbl.kg15) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] finals sms.reverse (WSym.ymark :: (sel.reverse ++ WSym.ssep :: trailer))
      [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h6b
  have h7 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.kg15) (cont := WLbl.c0)
    (upd := fun w => { w with sym := none }) rfl (by decide) sms.reverse
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] finals sms.reverse (WSym.ssep :: WSym.ymark
      :: (sel.reverse ++ WSym.ssep :: trailer)) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse, List.length_reverse] at h7
  have c1 := RunsTo.trans h0 h1
  have c2 := RunsTo.trans c1 h2
  have c3 := RunsTo.trans c2 h3
  have c4 := RunsTo.trans c3 (RunsTo.one h4)
  have c5 := RunsTo.trans c4 h5
  have c6 := RunsTo.trans c5 (RunsTo.one h6)
  have c6b := RunsTo.trans c6 (RunsTo.one h6b)
  refine ⟨_, _, ?_, RunsTo.trans c6b h7⟩
  omega

/-! ## The coupling -/

/-- **The word run's exit, coupled to the acceptance decision.** From the configuration the word
machinery leaves — the suffix table on the store stack, the declaration records parked, the frozen
edge store in hand — with the coupling's mark, the canonical encoded initial control tag, the
final-state declarations and the trailer on the frame, the machine selects the initial state's slot
and halts with the acceptance answer.

The slot is identified only by `selectStores`: which store the tag's own mask keeps. Nothing about
it is supplied as an index or as contents. -/
theorem couple_run (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q0 : Nat ⊕ Nat) (word : List Nat) (stores : List (List (List Bool)))
    (slot : List (List Bool)) (KQ NB : Nat) (trailer : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (hlenS : stores.length = states.length)
    (hsel : selectStores (maskFor states [q0]) stores = [slot])
    (hslot : ∀ m ∈ slot, m.length = states.length) (hNB : slot.length ≤ NB)
    (hstates : ∀ e ∈ A.edges, ∀ p ∈ e.targets, p ∈ states) (hq0 : q0 ∈ states)
    (hden : ∀ T, T ∈ Obligation.leadSetsDp states A q0 word ↔ ∃ b ∈ slot, T = maskOf states b) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ coupleBound states.length (stateStore states).length (edgeStore A.edges).length
            (stateStore [q0]).length (layerSyms stores).length (stateStore A.final).length
            KQ NB A.final.length ∧
      RunsTo wProgram j
        (wcfg .g18 w (wska [] (stateStore states).reverse (layerSyms stores)
          (stateStore states).reverse
          (WSym.zmark :: (stateStore [q0] ++ WSym.ssep
            :: (stateStore A.final ++ WSym.ssep :: trailer))) [] []
          (edgeStore A.edges).reverse [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck A q0 word)] [] (stateStore A.final) []
          trailer [] [] [] [] [])) := by
  obtain ⟨w0, h0⟩ := wordFinish_couple (stateStore states) (edgeStore A.edges)
    (layerSyms stores) (stateStore [q0] ++ WSym.ssep
      :: (stateStore A.final ++ WSym.ssep :: trailer)) w
  obtain ⟨j1, w1, hj1, h1⟩ := couplePre_run (stateStore states) (stateStore [q0])
    (stateStore A.final) (edgeStore A.edges) trailer (layerSyms stores) w0 (storeSyms_no_ssep _)
  obtain ⟨j2, w2, hj2, h2⟩ := maskZ_run states [q0] KQ
    (layerSyms stores ++ (stateStore states ++ WSym.ssep
      :: (stateStore A.final ++ WSym.ssep :: trailer))) w1 hKQ
  obtain ⟨j3, w3, hj3, h3⟩ := kgKey_run (stateStore [q0])
    (layerSyms stores ++ (stateStore states ++ WSym.ssep
      :: (stateStore A.final ++ WSym.ssep :: trailer))) (maskFor states [q0]) w2
  obtain ⟨j4, w4, drp, hj4, hdrp, h4⟩ := kgSel_run (maskFor states [q0]) stores
    (by rw [maskFor, List.length_map, hlenS])
    (stateStore states ++ WSym.ssep :: (stateStore A.final ++ WSym.ssep :: trailer)) [] [] w3
  have hsyms : selSyms (maskFor states [q0]) stores = storeSyms (slot.map maskToks) := by
    rw [selSyms, hsel, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hsyms, List.append_nil] at h4
  obtain ⟨j5, w5, hj5, h5⟩ := kgPost_run (stateStore states) (stateStore A.final) trailer
    (storeSyms (slot.map maskToks)).reverse drp w4
    (storeSyms_no_ssep _) (storeSyms_no_ssep _)
  rw [List.reverse_reverse] at h5
  obtain ⟨j6, w6, hj6, h6⟩ := accepts_machine states A q0 word slot KQ trailer w5 hKQ hslot
    hstates hq0 hden
  -- the chain
  have c1 := RunsTo.trans h0 h1
  have c2 := RunsTo.trans c1 h2
  have c3 := RunsTo.trans c2 h3
  have c4 := RunsTo.trans c3 h4
  have c5 := RunsTo.trans c4 h5
  refine ⟨_, _, ?_, RunsTo.trans c5 h6⟩
  -- the bound
  have hsel' : (storeSyms (slot.map maskToks)).length ≤ (layerSyms stores).length := by
    rw [← hsyms]
    exact selSyms_length_le _ _
  have hmask : (maskFor states [q0]).length = states.length := by
    rw [maskFor, List.length_map]
  have hacc : acceptBound states.length slot.length
      (storeSyms (slot.map maskToks)).length
      ≤ acceptBound states.length NB (layerSyms stores).length := by
    simp only [acceptBound]
    have := Nat.mul_le_mul_right (acceptStepBound states.length) hNB
    omega
  rw [List.length_reverse] at hj5
  rw [hmask] at hj3
  rw [hlenS] at hj4
  rw [List.length_singleton] at hj2
  rw [List.length_nil, Nat.add_zero] at hdrp
  simp only [coupleBound, coupleMoveBound]
  omega

theorem coupleBound_mono_L {NS SM TB TG L L' FN KQ NB FL : Nat} (h : L ≤ L') :
    coupleBound NS SM TB TG L FN KQ NB FL ≤ coupleBound NS SM TB TG L' FN KQ NB FL := by
  simp only [coupleBound, coupleMoveBound, coupleSelBound, acceptBound]
  omega

/-- **The word run to the acceptance answer, in one run.** From the canonical initial stack word,
the declaration records, the edge store, the final-state declarations and the canonical encoded
initial control tag — and nothing else — the machine builds the suffix table, selects the initial
state's slot out of it by that tag, decides the slot, and halts with the exact Boolean of
`Automaton.Accepts`. The trailer is untouched.

No index, no slot and no mask is computed in Lean: the layer is the word machinery's own, the key
mask is written on the machine from the tag, and the selection is a scan. -/
theorem wordAccept_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q0 : Nat ⊕ Nat) (NT ST SS KQ WG STL ME SLM SQ K LT SP SW : Nat) (word : List Nat)
    (stores : List (List (List Bool))) (trailer : List WSym) (w : WSt)
    (hnd : states.Nodup) (hq0 : q0 ∈ states)
    (hstates : ∀ e ∈ A.edges, ∀ p ∈ e.targets, p ∈ states)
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
    ∃ (j : Nat) (w' : WSt),
      j ≤ wordBound states.length NT ST (stateStore states).length SS KQ WG
            (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
            (2 ^ states.length) K SW word.length
          + coupleBound states.length (stateStore states).length (edgeStore A.edges).length
              (stateStore [q0]).length SP (stateStore A.final).length KQ (2 ^ states.length)
              A.final.length ∧
      RunsTo wProgram j
        (wcfg .g0 w (wska [] [] (layerSyms stores) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.esep
            :: (letterStore word.reverse ++ WSym.ssep :: (WSym.zmark
              :: (stateStore [q0] ++ WSym.ssep
                :: (stateStore A.final ++ WSym.ssep :: trailer)))))) [] [] [] [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck A q0 word)] [] (stateStore A.final) []
          trailer [] [] [] [] [])) := by
  obtain ⟨j1, w1, out, hj1, hrun, hlen, hsem, hok', hndO, hsz⟩ :=
    word_pre_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW word.reverse stores
      (Obligation.baseTable states)
      (WSym.zmark :: (stateStore [q0] ++ WSym.ssep
        :: (stateStore A.final ++ WSym.ssep :: trailer))) w
      hW hKQ hlenS hok hndS hden hSPs hSPcap hSW (fun γ hγ => hcs γ (List.mem_reverse.1 hγ))
  rw [List.length_reverse] at hj1
  rw [← leadTable_foldl states A word.reverse, List.reverse_reverse] at hsem
  obtain ⟨slot, hsel, hzip⟩ := selectStores_maskFor_single q0 states out hlen hnd hq0
  have hslotmem : slot ∈ out := (List.of_mem_zip hzip).2
  obtain ⟨hcanon, hNB⟩ := hok' slot hslotmem
  have hslot : ∀ m ∈ slot, m.length = states.length := by
    intro m hm
    obtain ⟨T, hT⟩ := hcanon m hm
    rw [hT, maskFor, List.length_map]
  obtain ⟨j2, w2, hj2, hrun2⟩ := couple_run states A q0 word out slot KQ (2 ^ states.length)
    trailer w1 hKQ hlen hsel hslot hNB hstates hq0
    (layerDen_mem states (Obligation.tableLookup (Obligation.leadTable states A word)) out hsem
      q0 slot hzip)
  refine ⟨j1 + j2, w2, ?_, RunsTo.trans hrun hrun2⟩
  have hmono := coupleBound_mono_L (NS := states.length) (SM := (stateStore states).length)
    (TB := (edgeStore A.edges).length) (TG := (stateStore [q0]).length)
    (FN := (stateStore A.final).length) (KQ := KQ) (NB := 2 ^ states.length)
    (FL := A.final.length) (Nat.le_trans hsz hSPcap)
  simp only [wordBound, wordFinishBound, wordPreBound] at hj1 ⊢
  omega

end Silmaril.Proofs.Computability.Pds.Store

end
