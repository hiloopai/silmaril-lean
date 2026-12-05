module

public import Silmaril.Proofs.Computability.Pds.Store.Fuel
public import Silmaril.Computability.Pds.Saturation.Thms

/-!
# The acceptance decision

After saturation, a query is decided by one question: reading the initial stack word from the
initial control state, is there an obligation set that is **entirely final**? The suffix table the
word machinery already builds holds those sets, one slot per declaration, as masks. This module
decides the slot.

The final mask is **not supplied**: it is written by the same mask writer the edge machinery
uses, from the final-state declarations, so the only inputs are canonical records. One
declaration at a time, one set at a time:

* a set bit the final mask does not carry clears the flag;
* a record's separator with the flag still set **accepts**;
* the entry's own end — no sets at all — **rejects**.

An empty obligation set has no set bits, so it accepts. The answer is written as a token on the
key stack: `s` for accepted, `u` for rejected.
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

/-! ## The decision's own steps -/

theorem step_ay0_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .ay0 w s) = some (wcfg .ay3 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .ay0) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil, Option.isNone_none,
    Bool.cond_true]
  rw [upd_self h]
  rfl

theorem step_ay0_ssep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.ssep :: xs) :
    TM2.step wProgram (wcfg .ay0 w s) = some (wcfg .ay3 { w with sym := some WSym.ssep } s) := by
  show some (TM2.stepAux (wProgram .ay0) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true, Function.update_idem,
    Function.update_self]
  rw [← h, upd_id]
  rfl

theorem step_ay0_sep_true (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.sep :: xs) (hok : w.eq = true) :
    TM2.step wProgram (wcfg .ay0 w s)
      = some (wcfg .ay2 { w with sym := some WSym.sep } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .ay0) w s) = _
  have hb : ((some WSym.sep == some WSym.ssep) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, beq_self_eq_true, Bool.cond_true, hok]
  rfl

theorem step_ay0_sep_false (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.sep :: xs) (hok : w.eq = false) :
    TM2.step wProgram (wcfg .ay0 w s)
      = some (wcfg .ay1 { w with sym := some WSym.sep } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .ay0) w s) = _
  have hb : ((some WSym.sep == some WSym.ssep) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, beq_self_eq_true, Bool.cond_true, hok, Bool.cond_false]
  rfl

/-- **A set bit the final mask carries**: the flag stands. -/
theorem step_ay0_set_final (w : WSt) (s : WStk → List WSym) (xs ys : List WSym)
    (h : s .cand = WSym.tok Tok.s :: xs) (ho : s .out = WSym.tok Tok.s :: ys) :
    TM2.step wProgram (wcfg .ay0 w s)
      = some (wcfg .ay0 { w with sym := some (WSym.tok Tok.s) }
          (Function.update (Function.update (Function.update s .cand xs) .out ys) .obk
            (WSym.tok Tok.s :: s .obk))) := by
  show some (TM2.stepAux (wProgram .ay0) w s) = _
  have hb : ((some (WSym.tok Tok.s) == some WSym.ssep) = false) := by decide
  have hb2 : ((some (WSym.tok Tok.s) == some WSym.sep) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, beq_self_eq_true, Bool.cond_true, Option.getD_some,
    Function.update_of_ne (by decide : WStk.out ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.obk ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.obk ≠ WStk.out), ho]
  rfl

/-- **A set bit the final mask does not carry**: the flag falls, and this set is out. -/
theorem step_ay0_set_other (w : WSt) (s : WStk → List WSym) (xs ys : List WSym) (y : WSym)
    (h : s .cand = WSym.tok Tok.s :: xs) (ho : s .out = y :: ys)
    (hy : y ≠ WSym.tok Tok.s) :
    TM2.step wProgram (wcfg .ay0 w s)
      = some (wcfg .ay0 { sym := some y, eq := false, hit := w.hit }
          (Function.update (Function.update (Function.update s .cand xs) .out ys) .obk
            (y :: s .obk))) := by
  show some (TM2.stepAux (wProgram .ay0) w s) = _
  have hb : ((some (WSym.tok Tok.s) == some WSym.ssep) = false) := by decide
  have hb2 : ((some (WSym.tok Tok.s) == some WSym.sep) = false) := by decide
  have hb3 : ((some y == some (WSym.tok Tok.s)) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hy
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, beq_self_eq_true, Bool.cond_true, Option.getD_some, hb3,
    Function.update_of_ne (by decide : WStk.out ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.obk ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.obk ≠ WStk.out), ho]
  rfl

/-- **A clear bit**: nothing is required of it, whatever the final mask says. -/
theorem step_ay0_clear (w : WSt) (s : WStk → List WSym) (xs ys : List WSym) (x y : WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.ssep) (hx2 : x ≠ WSym.sep)
    (hx3 : x ≠ WSym.tok Tok.s) (ho : s .out = y :: ys) :
    TM2.step wProgram (wcfg .ay0 w s)
      = some (wcfg .ay0 { w with sym := some y }
          (Function.update (Function.update (Function.update s .cand xs) .out ys) .obk
            (y :: s .obk))) := by
  show some (TM2.stepAux (wProgram .ay0) w s) = _
  have hb : ((some x == some WSym.ssep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  have hb2 : ((some x == some WSym.sep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx2
  have hb3 : ((some x == some (WSym.tok Tok.s)) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx3
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, hb3, Option.getD_some,
    Function.update_of_ne (by decide : WStk.out ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.obk ≠ WStk.cand),
    Function.update_of_ne (by decide : WStk.obk ≠ WStk.out), ho]
  rfl

/-! ## One obligation set, decided

One declaration at a time: the set's bit against the final mask's. What is walked of the final
mask is parked, so the next set can have it back. -/

theorem maskFor_cons (q : Nat ⊕ Nat) (qs : List (Nat ⊕ Nat)) (T : List (Nat ⊕ Nat)) :
    maskFor (q :: qs) T = decide (q ∈ T) :: maskFor qs T := by
  rw [maskFor, List.map_cons, ← maskFor]

theorem maskOf_cons_true (q : Nat ⊕ Nat) (qs : List (Nat ⊕ Nat)) (bs : List Bool) :
    maskOf (q :: qs) (true :: bs) = q :: maskOf qs bs := rfl

theorem maskOf_cons_false (q : Nat ⊕ Nat) (qs : List (Nat ⊕ Nat)) (bs : List Bool) :
    maskOf (q :: qs) (false :: bs) = maskOf qs bs := rfl

theorem forall_mem_cons_iff (q : Nat ⊕ Nat) (T finals : List (Nat ⊕ Nat)) :
    (∀ p ∈ q :: T, p ∈ finals) ↔ (q ∈ finals ∧ ∀ p ∈ T, p ∈ finals) := by
  constructor
  · intro h
    exact ⟨h q (List.mem_cons_self ..), fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
  · intro ⟨h1, h2⟩ p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact h1
    · exact h2 p hp'

/-- **One set, walked against the final mask.** The flag falls exactly when the set holds a
declaration the final mask does not. -/
theorem ayBits_run (finals : List (Nat ⊕ Nat)) :
    ∀ (states : List (Nat ⊕ Nat)) (m : List Bool), m.length = states.length →
      ∀ (ok : Bool) (rest fb ob st : List WSym) (w : WSt),
      ∃ (w' : WSt), w'.eq = (ok && decide (∀ q ∈ maskOf states m, q ∈ finals)) ∧
        RunsTo wProgram states.length
          (wcfg .ay0 { sym := w.sym, eq := ok, hit := w.hit }
            (wska [] [] st [] (maskSyms m ++ WSym.sep :: rest) []
              (maskSyms (maskFor states finals) ++ fb) ob [] []))
          (wcfg .ay0 w' (wska [] [] st [] (WSym.sep :: rest) [] fb
            ((maskSyms (maskFor states finals)).reverse ++ ob) [] [])) := by
  intro states
  induction states with
  | nil =>
    intro m hm ok rest fb ob st w
    have hm0 : m = [] := List.eq_nil_of_length_eq_zero (by simpa using hm)
    subst hm0
    refine ⟨{ sym := w.sym, eq := ok, hit := w.hit }, ?_, ?_⟩
    · simp [maskOf]
    · simp only [maskSyms, maskToks, maskFor, List.map_nil, List.nil_append, List.length_nil,
        List.reverse_nil]
      exact RunsTo.refl wProgram _
  | cons q qs ih =>
    intro m hm ok rest fb ob st w
    obtain ⟨b, bs, rfl⟩ : ∃ b bs, m = b :: bs := by
      cases m with
      | nil => exact absurd hm (by simp)
      | cons b bs => exact ⟨b, bs, rfl⟩
    have hlen : bs.length = qs.length := by simpa using hm
    have hcount : (q :: qs).length = 1 + qs.length := by
      simp only [List.length_cons]
      omega
    rw [maskSyms_cons, maskFor_cons, maskSyms_cons, List.cons_append, List.cons_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, hcount]
    by_cases hb : b = true
    · subst hb
      by_cases hq : q ∈ finals
      · have hbit : bitSym (decide (q ∈ finals)) = WSym.tok Tok.s := by simp [bitSym, hq]
        have h1 := step_ay0_set_final { sym := w.sym, eq := ok, hit := w.hit }
          (wska [] [] st [] (bitSym true :: (maskSyms bs ++ WSym.sep :: rest)) []
            (bitSym (decide (q ∈ finals)) :: (maskSyms (maskFor qs finals) ++ fb)) ob [] [])
          (maskSyms bs ++ WSym.sep :: rest) (maskSyms (maskFor qs finals) ++ fb)
          (by rw [wska_at_cand]; rfl) (by rw [wska_at_out, hbit])
        simp only [wska_cand, wska_out, wska_obk, wska_at_obk] at h1
        obtain ⟨w', hw', h2⟩ := ih bs hlen ok rest fb (WSym.tok Tok.s :: ob) st
          { sym := some (WSym.tok Tok.s), eq := ok, hit := w.hit }
        refine ⟨w', ?_, ?_⟩
        · rw [hw', maskOf_cons_true]
          congr 1
          refine decide_eq_decide.2 ?_
          rw [forall_mem_cons_iff]
          exact ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩
        · simp only [hbit] at h1 ⊢
          exact RunsTo.trans (RunsTo.one h1) h2
      · have hbit : bitSym (decide (q ∈ finals)) = WSym.tok Tok.u := by simp [bitSym, hq]
        have h1 := step_ay0_set_other { sym := w.sym, eq := ok, hit := w.hit }
          (wska [] [] st [] (bitSym true :: (maskSyms bs ++ WSym.sep :: rest)) []
            (bitSym (decide (q ∈ finals)) :: (maskSyms (maskFor qs finals) ++ fb)) ob [] [])
          (maskSyms bs ++ WSym.sep :: rest) (maskSyms (maskFor qs finals) ++ fb)
          (bitSym (decide (q ∈ finals))) (by rw [wska_at_cand]; rfl) (by rw [wska_at_out])
          (by rw [hbit]; decide)
        simp only [wska_cand, wska_out, wska_obk, wska_at_obk] at h1
        obtain ⟨w', hw', h2⟩ := ih bs hlen false rest fb
          (bitSym (decide (q ∈ finals)) :: ob) st
          { sym := some (bitSym (decide (q ∈ finals))), eq := false, hit := w.hit }
        refine ⟨w', ?_, ?_⟩
        · rw [hw', maskOf_cons_true]
          simp [hq]
        · exact RunsTo.trans (RunsTo.one h1) h2
    · have hb' : b = false := by simpa using hb
      subst hb'
      have h1 := step_ay0_clear { sym := w.sym, eq := ok, hit := w.hit }
        (wska [] [] st [] (bitSym false :: (maskSyms bs ++ WSym.sep :: rest)) []
          (bitSym (decide (q ∈ finals)) :: (maskSyms (maskFor qs finals) ++ fb)) ob [] [])
        (maskSyms bs ++ WSym.sep :: rest) (maskSyms (maskFor qs finals) ++ fb) (bitSym false)
        (bitSym (decide (q ∈ finals))) (by rw [wska_at_cand]) (by decide) (by decide)
        (by decide) (by rw [wska_at_out])
      simp only [wska_cand, wska_out, wska_obk, wska_at_obk] at h1
      obtain ⟨w', hw', h2⟩ := ih bs hlen ok rest fb (bitSym (decide (q ∈ finals)) :: ob) st
        { sym := some (bitSym (decide (q ∈ finals))), eq := ok, hit := w.hit }
      refine ⟨w', ?_, ?_⟩
      · rw [hw', maskOf_cons_false]
      · exact RunsTo.trans (RunsTo.one h1) h2

/-! ## The final mask, and the entry decided

The writer that produces an edge's mask produces this one: from the **final-state declarations**,
against the declaration records. Its return is dispatched on the acceptance mark, so the decision
begins with the final mask on the output stack and the flag set. -/

/-- **The writer's return, on the acceptance mark**: the decision takes over, with the flag
set. -/
theorem step_c8_ymark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.ymark :: xs) :
    TM2.step wProgram (wcfg .c8 w s)
      = some (wcfg .ay0 { sym := some WSym.ymark, eq := true, hit := w.hit }
          (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .c8) w s) = _
  have hb : ((some WSym.ymark == some WSym.tmark) = false) := by decide
  have hb2 : ((some WSym.ymark == some WSym.nmark) = false) := by decide
  have hb3 : ((some WSym.ymark == some WSym.jmark) = false) := by decide
  have hb4 : ((some WSym.ymark == some WSym.amark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, hb3, hb4, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The final mask, written from the final-state declarations** — the same writer, dispatched
into the decision. -/
theorem maskY_run (states finals : List (Nat ⊕ Nat)) (KQ : Nat) (rest : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore finals).length KQ finals.length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore finals) []
          (stateStore states ++ WSym.ssep :: WSym.ymark :: rest) [] [] [] [] []))
        (wcfg .ay0 { sym := some WSym.ymark, eq := true, hit := w'.hit }
          (wska [] [] (stateStore finals) [] rest []
            (maskSyms (maskFor states finals) ++ [WSym.sep]) [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := bits_run finals KQ states (WSym.ymark :: rest) [] w hKQ
  simp only [List.append_nil] at h1
  have h2 := step_pushc (k := WStk.out) (x := WSym.sep) (L := WLbl.c5) (L' := WLbl.c7) rfl w1
    (wska [] [] (stateStore finals) [] (WSym.ymark :: rest)
      (maskSyms (maskFor states finals)).reverse [] [] [] [])
  simp only [wska_at_out, wska_out] at h2
  obtain ⟨w3, h3⟩ := scanSeq_run_end (src := WStk.cbk) (dst := WStk.out) (self := WLbl.c7)
    (cont := WLbl.c8) rfl (by decide) (maskSyms (maskFor states finals)).reverse
    (by
      intro x hx
      exact maskSyms_no_esep _ x (List.mem_reverse.1 hx))
    w1
    (wska [] [] (stateStore finals) [] (WSym.ymark :: rest)
      (maskSyms (maskFor states finals)).reverse [WSym.sep] [] [] []) rfl
  simp only [wska_at_out, wska_cbk, wska_out, List.reverse_reverse] at h3
  have h4 := step_c8_ymark { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] (stateStore finals) [] (WSym.ymark :: rest) []
      (maskSyms (maskFor states finals) ++ [WSym.sep]) [] [] []) rest (wska_at_cand ..)
  rw [wska_cand] at h4
  have c1 := RunsTo.trans h1 (RunsTo.one h2)
  have c2 := RunsTo.trans c1 h3
  refine ⟨_, _, ?_, RunsTo.trans c2 (RunsTo.one h4)⟩
  have hml : (maskSyms (maskFor states finals)).reverse.length = states.length := by
    rw [List.length_reverse, maskSyms_eq, List.length_map, maskFor, List.length_map]
  simp only [maskBound, hml]
  omega

/-- **The answer written, and what is left of the entry dropped.** -/
theorem ayTail_run (ans : WSym) (ent rest fb ob st : List WSym)
    (hent : ∀ x ∈ ent, x ≠ WSym.ssep) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ fb.length + ob.length + 2 * ent.length + 6 ∧
      RunsTo wProgram j
        (wcfg .ay4 w (wska [ans] [] st [] (ent ++ WSym.ssep :: rest) [] fb ob [] []))
        (whlt w' (wska [ans] [] st [] rest [] [] [] [] [])) := by
  have h0 := drain_run (src := WStk.out) (self := WLbl.ay4) (cont := WLbl.ay5) rfl fb w
    (wska [ans] [] st [] (ent ++ WSym.ssep :: rest) [] fb ob [] []) rfl
  simp only [wska_out] at h0
  have h1 := drain_run (src := WStk.obk) (self := WLbl.ay5) (cont := WLbl.ay6) rfl ob
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [ans] [] st [] (ent ++ WSym.ssep :: rest) [] [] ob [] []) rfl
  simp only [wska_obk] at h1
  obtain ⟨w2, h2⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.ay6)
    (cont := WLbl.ay7) rfl (by decide) ent hent rest
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [ans] [] st [] (ent ++ WSym.ssep :: rest) [] [] [] [] []) rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h2
  have h3 := drain_run (src := WStk.obk) (self := WLbl.ay7) (cont := WLbl.ay8) rfl
    ent.reverse w2 (wska [ans] [] st [] rest [] [] ent.reverse [] []) rfl
  simp only [wska_obk, List.length_reverse] at h3
  have h4 := step_hlt (L := WLbl.ay8) rfl
    { sym := none, eq := w2.eq, hit := w2.hit } (wska [ans] [] st [] rest [] [] [] [] [])
  have c1 := RunsTo.trans h0 (RunsTo.trans h1 h2)
  refine ⟨_, _, ?_, RunsTo.trans c1 (RunsTo.trans h3 (RunsTo.one h4))⟩
  omega

/-- **The entry, decided.** One obligation set at a time: the first that is entirely final
accepts, and the entry's own end — no sets at all — rejects. The answer is a token on the key
stack. -/
theorem ayLoop_run (states finals : List (Nat ⊕ Nat)) :
    ∀ (ms : List (List Bool)), (∀ m ∈ ms, m.length = states.length) →
      ∀ (rest st : List WSym) (w : WSt),
      ∃ (j : Nat) (w' : WSt),
        j ≤ acceptBound states.length ms.length (storeSyms (ms.map maskToks)).length ∧
        RunsTo wProgram j
          (wcfg .ay0 { sym := w.sym, eq := true, hit := w.hit }
            (wska [] [] st [] (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest) []
              (maskSyms (maskFor states finals) ++ [WSym.sep]) [] [] []))
          (whlt w' (wska [bitSym (decide (∃ m ∈ ms, ∀ q ∈ maskOf states m, q ∈ finals))] []
            st [] rest [] [] [] [] [])) := by
  intro ms
  induction ms with
  | nil =>
    intro _ rest st w
    set w0 : WSt := { sym := w.sym, eq := true, hit := w.hit } with hw0
    have h0 := step_ay0_ssep w0
      (wska [] [] st [] (WSym.ssep :: rest) []
        (maskSyms (maskFor states finals) ++ [WSym.sep]) [] [] []) rest (wska_at_cand ..)
    have h1 := step_pushc (k := WStk.key) (x := WSym.tok Tok.u) (L := WLbl.ay3)
      (L' := WLbl.ay4) rfl { w0 with sym := some WSym.ssep }
      (wska [] [] st [] (WSym.ssep :: rest) []
        (maskSyms (maskFor states finals) ++ [WSym.sep]) [] [] [])
    simp only [wska_at_key, wska_key] at h1
    obtain ⟨j2, w2, hj2, h2⟩ := ayTail_run (WSym.tok Tok.u) [] rest
      (maskSyms (maskFor states finals) ++ [WSym.sep]) [] st (by simp)
      { w0 with sym := some WSym.ssep }
    simp only [List.nil_append] at h2
    refine ⟨1 + (1 + j2), w2, ?_, ?_⟩
    · simp only [acceptBound, acceptStepBound, List.length_nil, Nat.zero_mul, Nat.zero_add,
        List.map_nil, storeSyms, List.flatMap_nil] at hj2 ⊢
      have hml : (maskSyms (maskFor states finals) ++ [WSym.sep]).length = states.length + 1 := by
        rw [List.length_append, maskSyms_eq, List.length_map, maskFor, List.length_map]
        rfl
      omega
    · have hans : bitSym (decide (∃ m ∈ ([] : List (List Bool)),
          ∀ q ∈ maskOf states m, q ∈ finals)) = WSym.tok Tok.u := by
        rw [decide_eq_false (by simp : ¬ ∃ m ∈ ([] : List (List Bool)),
          ∀ q ∈ maskOf states m, q ∈ finals)]
        rfl
      rw [hans]
      simp only [List.map_nil, storeSyms, List.flatMap_nil, List.nil_append]
      exact RunsTo.trans (RunsTo.one h0) (RunsTo.trans (RunsTo.one h1) h2)
  | cons m ms ih =>
    intro hms rest st w
    have hm : m.length = states.length := hms m (List.mem_cons_self ..)
    have hsplit : storeSyms ((m :: ms).map maskToks) ++ WSym.ssep :: rest
        = maskSyms m ++ WSym.sep :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest) := by
      rw [List.map_cons, storeSyms_cons, recSyms, ← maskSyms]
      simp [List.append_assoc]
    rw [hsplit]
    obtain ⟨w1, hw1, h1⟩ := ayBits_run finals states m hm true
      (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest) [WSym.sep] [] st w
    simp only [Bool.true_and] at hw1
    simp only [List.append_nil] at h1
    by_cases hok : ∀ q ∈ maskOf states m, q ∈ finals
    · -- this set is entirely final: accepted
      have hflag : w1.eq = true := by rw [hw1]; exact decide_eq_true hok
      have h2 := step_ay0_sep_true w1
        (wska [] [] st [] (WSym.sep :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest)) []
          [WSym.sep] (maskSyms (maskFor states finals)).reverse [] [])
        (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest) (wska_at_cand ..) hflag
      simp only [wska_cand] at h2
      have h3 := step_pushc (k := WStk.key) (x := WSym.tok Tok.s) (L := WLbl.ay2)
        (L' := WLbl.ay4) rfl { w1 with sym := some WSym.sep }
        (wska [] [] st [] (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest) [] [WSym.sep]
          (maskSyms (maskFor states finals)).reverse [] [])
      simp only [wska_at_key, wska_key] at h3
      obtain ⟨j4, w4, hj4, h4⟩ := ayTail_run (WSym.tok Tok.s) (storeSyms (ms.map maskToks)) rest
        [WSym.sep] (maskSyms (maskFor states finals)).reverse st (storeSyms_no_ssep _)
        { w1 with sym := some WSym.sep }
      refine ⟨states.length + (1 + (1 + j4)), w4, ?_, ?_⟩
      · have hml : (maskSyms (maskFor states finals)).reverse.length = states.length := by
          rw [List.length_reverse, maskSyms_eq, List.length_map, maskFor, List.length_map]
        have hent : (storeSyms (ms.map maskToks)).length
            ≤ (storeSyms ((m :: ms).map maskToks)).length := by
          rw [List.map_cons, storeSyms_cons, List.length_append]
          omega
        have hmul : (m :: ms).length * (2 * states.length + 2)
            = ms.length * (2 * states.length + 2) + (2 * states.length + 2) := by
          rw [List.length_cons, Nat.succ_mul]
        simp only [hml, List.length_singleton] at hj4
        simp only [acceptBound, acceptStepBound]
        omega
      · have hans : bitSym (decide (∃ m' ∈ m :: ms, ∀ q ∈ maskOf states m', q ∈ finals))
            = WSym.tok Tok.s := by
          rw [decide_eq_true (⟨m, List.mem_cons_self .., hok⟩ :
            ∃ m' ∈ m :: ms, ∀ q ∈ maskOf states m', q ∈ finals)]
          rfl
        rw [hans]
        exact RunsTo.trans h1 (RunsTo.trans (RunsTo.one h2)
          (RunsTo.trans (RunsTo.one h3) h4))
    · -- it is not: the final mask goes back and the next set is tried
      have hflag : w1.eq = false := by rw [hw1]; exact decide_eq_false hok
      have h2 := step_ay0_sep_false w1
        (wska [] [] st [] (WSym.sep :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest)) []
          [WSym.sep] (maskSyms (maskFor states finals)).reverse [] [])
        (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest) (wska_at_cand ..) hflag
      simp only [wska_cand] at h2
      have h3 := xfer_run (src := WStk.obk) (dst := WStk.out) (self := WLbl.ay1)
        (cont := WLbl.ay0) (upd := fun w => { w with sym := none, eq := true }) rfl (by decide)
        (maskSyms (maskFor states finals)).reverse { w1 with sym := some WSym.sep }
        (wska [] [] st [] (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest) [] [WSym.sep]
          (maskSyms (maskFor states finals)).reverse [] []) rfl
      simp only [wska_at_out, wska_obk, wska_out, List.reverse_reverse,
        List.length_reverse] at h3
      obtain ⟨j4, w4, hj4, h4⟩ := ih (fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')) rest st
        { sym := none, eq := true, hit := w1.hit }
      have hans : (∃ m' ∈ m :: ms, ∀ q ∈ maskOf states m', q ∈ finals)
          ↔ (∃ m' ∈ ms, ∀ q ∈ maskOf states m', q ∈ finals) := by
        constructor
        · intro ⟨m', hm', h⟩
          rcases List.mem_cons.1 hm' with rfl | hrest
          · exact absurd h hok
          · exact ⟨m', hrest, h⟩
        · intro ⟨m', hm', h⟩
          exact ⟨m', List.mem_cons_of_mem _ hm', h⟩
      refine ⟨states.length + (1 + ((maskSyms (maskFor states finals)).length + 1 + j4)), w4,
        ?_, ?_⟩
      · have hml : (maskSyms (maskFor states finals)).length = states.length := by
          rw [maskSyms_eq, List.length_map, maskFor, List.length_map]
        have hent : (storeSyms (ms.map maskToks)).length + states.length + 1
            ≤ (storeSyms ((m :: ms).map maskToks)).length := by
          rw [List.map_cons, storeSyms_cons, List.length_append, recSyms, List.length_append,
            List.length_map, maskToks, List.length_map, hm, List.length_singleton]
          omega
        have hmul : (m :: ms).length * (2 * states.length + 2)
            = ms.length * (2 * states.length + 2) + (2 * states.length + 2) := by
          rw [List.length_cons, Nat.succ_mul]
        have hb4 : j4 ≤ ms.length * (2 * states.length + 2)
            + 2 * (storeSyms (ms.map maskToks)).length + 2 * states.length + 10 := hj4
        simp only [acceptBound, acceptStepBound]
        rw [hml]
        omega
      · have hbit : bitSym (decide (∃ m' ∈ m :: ms, ∀ q ∈ maskOf states m', q ∈ finals))
            = bitSym (decide (∃ m' ∈ ms, ∀ q ∈ maskOf states m', q ∈ finals)) := by
          congr 1
          exact decide_eq_decide.2 hans
        rw [hbit]
        exact RunsTo.trans h1 (RunsTo.trans (RunsTo.one h2) (RunsTo.trans h3 h4))

/-! ## The decision, end to end

The final mask is written from the final-state declarations and the entry is decided against it:
one run, from canonical regions only, to a Boolean on the key stack. -/

/-- **The acceptance pass.** The final-state declarations are on the store stack, the declaration
records and the acceptance mark are on the frame, and below them the initial state's obligation
entry — a store of masks, exactly as a layer slot holds it — and the trailer. What halts is the
answer: `s` when some obligation set is entirely final, `u` when none is, with the final-state
declarations and the **trailer** preserved. -/
theorem accept_run (states finals : List (Nat ⊕ Nat)) (ms : List (List Bool)) (KQ : Nat)
    (rest : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (hms : ∀ m ∈ ms, m.length = states.length) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore finals).length KQ finals.length
          + acceptBound states.length ms.length (storeSyms (ms.map maskToks)).length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore finals) []
          (stateStore states ++ WSym.ssep :: WSym.ymark
            :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest)) [] [] [] [] []))
        (whlt w' (wska [bitSym (decide (∃ m ∈ ms, ∀ q ∈ maskOf states m, q ∈ finals))] []
          (stateStore finals) [] rest [] [] [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := maskY_run states finals KQ
    (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest) w hKQ
  obtain ⟨j2, w2, hj2, h2⟩ := ayLoop_run states finals ms hms rest (stateStore finals)
    { sym := some WSym.ymark, eq := true, hit := w1.hit }
  exact ⟨j1 + j2, w2, by omega, RunsTo.trans h1 h2⟩

/-- **A layer's slot, read off its denotation**: what `word_leadTable` proves of the whole layer,
for the one declaration the query starts from. This is the interface the acceptance pass takes:
the entry it decides is exactly that slot. -/
theorem forall₂_zip_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a b, (a, b) ∈ l₁.zip l₂ → R a b := by
  intro l₁ l₂ h
  induction h with
  | nil => intro a b hab; simp at hab
  | @cons x y xs ys hxy _ ih =>
    intro a b hab
    rw [List.zip_cons_cons, List.mem_cons] at hab
    rcases hab with heq | hrest
    · rw [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact hxy
    · exact ih a b hrest

theorem layerDen_mem (states : List (Nat ⊕ Nat))
    (ent : (Nat ⊕ Nat) → List (List (Nat ⊕ Nat))) (out : List (List (List Bool)))
    (h : LayerDen states out ent) (q : Nat ⊕ Nat) (ms : List (List Bool))
    (hq : (q, ms) ∈ states.zip out) :
    ∀ T, T ∈ ent q ↔ ∃ b ∈ ms, T = maskOf states b :=
  forall₂_zip_mem h q ms hq

/-- **And the answer is the repository's acceptance semantics.** Given that the entry denotes the
initial state's obligation sets — which is what a layer slot denotes — the machine's Boolean is
`A.Accepts q₀ word` exactly.

No mask, no final mask and no answer is computed in Lean: the entry is the suffix table's own
slot, the final mask is written by the machine from the final-state declarations, and the answer
is the token the machine halts with. -/
theorem accepts_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q0 : Nat ⊕ Nat) (word : List Nat) (ms : List (List Bool)) (KQ : Nat)
    (rest : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (hms : ∀ m ∈ ms, m.length = states.length)
    (hstates : ∀ e ∈ A.edges, ∀ p ∈ e.targets, p ∈ states) (hq0 : q0 ∈ states)
    (hden : ∀ T, T ∈ Obligation.leadSetsDp states A q0 word ↔ ∃ b ∈ ms, T = maskOf states b) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore A.final).length KQ A.final.length
          + acceptBound states.length ms.length (storeSyms (ms.map maskToks)).length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore A.final) []
          (stateStore states ++ WSym.ssep :: WSym.ymark
            :: (storeSyms (ms.map maskToks) ++ WSym.ssep :: rest)) [] [] [] [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck A q0 word)] [] (stateStore A.final) []
          rest [] [] [] [] [])) := by
  obtain ⟨j, w', hj, hrun⟩ := accept_run states A.final ms KQ rest w hKQ hms
  refine ⟨j, w', hj, ?_⟩
  have hiff : (∃ m ∈ ms, ∀ q ∈ maskOf states m, q ∈ A.final) ↔ A.Accepts q0 word := by
    rw [Saturation.accepts_iff_exists_leads_final]
    constructor
    · intro ⟨m, hm, hall⟩
      have hmem : maskOf states m ∈ Obligation.leadSetsDp states A q0 word :=
        (hden (maskOf states m)).2 ⟨m, hm, rfl⟩
      obtain ⟨T', hT', hcanon⟩ :=
        (Obligation.mem_leadSetsDp_iff hstates word q0 hq0 (maskOf states m)).1 hmem
      refine ⟨T', hT', fun p hp => ?_⟩
      have hps : ∀ p ∈ T', p ∈ states := Saturation.leads_mem_states hstates word q0 hq0 T' hT'
      have : p ∈ Saturation.canon states T' :=
        (Saturation.mem_canon_iff_of_subset hps p).2 hp
      exact hall p (by rw [hcanon]; exact this)
    · intro ⟨T', hT', hfin⟩
      have hps : ∀ p ∈ T', p ∈ states := Saturation.leads_mem_states hstates word q0 hq0 T' hT'
      have hmem : Saturation.canon states T' ∈ Obligation.leadSetsDp states A q0 word :=
        (Obligation.mem_leadSetsDp_iff hstates word q0 hq0 (Saturation.canon states T')).2
          ⟨T', hT', rfl⟩
      obtain ⟨m, hm, hmask⟩ := (hden (Saturation.canon states T')).1 hmem
      refine ⟨m, hm, fun p hp => ?_⟩
      have : p ∈ Saturation.canon states T' := by rw [hmask]; exact hp
      exact hfin p ((Saturation.mem_canon_iff_of_subset hps p).1 this)
  have hb : Saturation.acceptsCheck A q0 word
      = decide (∃ m ∈ ms, ∀ q ∈ maskOf states m, q ∈ A.final) := by
    rw [Bool.eq_iff_iff, Saturation.acceptsCheck_eq_true_iff, decide_eq_true_iff]
    exact hiff.symm
  rw [hb]
  exact hrun

end Silmaril.Proofs.Computability.Pds.Store

end
