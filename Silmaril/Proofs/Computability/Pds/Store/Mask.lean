module

public import Silmaril.Proofs.Computability.Pds.Store

/-!
# From an encoded edge's obligation tail to a mask

The layer runs of this topic read **masks** over the declaration list. This module builds them
on the machine, from the data a saturation round actually holds: the declarations and an edge's
obligation tail, both in `Encode`'s token encoding, with no mask supplied.

Two passes:

* `s0`–`s2` **split the tail**. It is a unary count and then the targets' encodings, each
  self-delimiting (`l`/`r` tag, unary index, terminator `s`), so dropping the count and writing
  a separator after every `s` turns it into the store of records a lookup reads.
* `c0`–`c8` **write the mask**. One bit per declaration, in declaration order: the declaration
  goes on the key, the store machine's own append-if-absent answers whether it occurs among the
  targets, the bit is written, and an absent declaration's appended record is taken straight
  back off — so the target store is restored exactly. The lookup's exit reads a mark (`bmark`)
  and comes back here instead of entering the candidate loop.

Tagged indexes are distinct records (`encState` is injective), and duplicate declarations are
read one position at a time, so they get equal bits.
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

/-! ## Dropping a unary count -/

theorem step_dropNum_nil {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = dropNum src self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, dropNum]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_dropNum_end {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = dropNum src self cont) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some (WSym.tok Tok.s) }
          (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, dropNum]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_dropNum_other {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = dropNum src self cont) (w : WSt) (s : WStk → List WSym)
    (x : WSym) (hx : x ≠ WSym.tok Tok.s) (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  have hb : ((some x) == some (WSym.tok Tok.s)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  rw [hL, dropNum]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false]
  rfl

/-- **The count prefix, dropped**: one transition per digit and one for its terminator. -/
theorem dropNum_run {src : WStk} {self cont : WLbl}
    (hL : wProgram self = dropNum src self cont) :
    ∀ (n : Nat) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = (encNat n).map WSym.tok ++ rest →
      ∃ (w' : WSt), RunsTo wProgram (n + 1) (wcfg self w s)
        (wcfg cont w' (Function.update s src rest)) := by
  intro n
  induction n with
  | zero =>
    intro rest w s hs
    refine ⟨{ w with sym := some (WSym.tok Tok.s) }, ?_⟩
    have h := step_dropNum_end hL w s rest (by
      rw [hs, encNat, List.replicate_zero, List.nil_append]
      rfl)
    simpa only [Nat.zero_add] using RunsTo.one h
  | succ n ih =>
    intro rest w s hs
    have hu : s src = WSym.tok Tok.u :: ((encNat n).map WSym.tok ++ rest) := by
      rw [hs, encNat, encNat, List.replicate_succ]
      rfl
    have h1 := step_dropNum_other hL w s (WSym.tok Tok.u) (by decide)
      ((encNat n).map WSym.tok ++ rest) hu
    obtain ⟨w', h2⟩ := ih rest { w with sym := some (WSym.tok Tok.u) }
      (Function.update s src ((encNat n).map WSym.tok ++ rest)) (by rw [Function.update_self])
    refine ⟨w', ?_⟩
    rw [Function.update_idem] at h2
    rw [show n + 1 + 1 = 1 + (n + 1) from by omega]
    exact RunsTo.trans (RunsTo.one h1) h2

/-! ## Splitting the targets into records -/

theorem step_s1_nil (w : WSt) (s : WStk → List WSym) (h : s .npre = []) :
    TM2.step wProgram (wcfg .s1 w s) = some (wcfg .s2 { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .s1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_s1_sep (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .npre = WSym.sep :: xs) :
    TM2.step wProgram (wcfg .s1 w s)
      = some (wcfg .s2 { w with sym := some WSym.sep } (Function.update s .npre xs)) := by
  show some (TM2.stepAux (wProgram .s1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_s1_end (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .npre = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg .s1 w s)
      = some (wcfg .s1 { w with sym := some (WSym.tok Tok.s) }
          (Function.update (Function.update s .npre xs) .pbk
            (WSym.sep :: WSym.tok Tok.s :: s .pbk))) := by
  show some (TM2.stepAux (wProgram .s1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_of_ne (by decide : WStk.pbk ≠ WStk.npre),
    Function.update_self, Function.update_idem]
  rfl

theorem step_s1_other (w : WSt) (s : WStk → List WSym) (t : Tok) (ht : t ≠ Tok.s)
    (xs : List WSym) (h : s .npre = WSym.tok t :: xs) :
    TM2.step wProgram (wcfg .s1 w s)
      = some (wcfg .s1 { w with sym := some (WSym.tok t) }
          (Function.update (Function.update s .npre xs) .pbk
            (WSym.tok t :: s .pbk))) := by
  show some (TM2.stepAux (wProgram .s1) w s) = _
  have hb : ((some (WSym.tok t)) == some WSym.sep) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact fun hc => by simp at hc
  have hb2 : ((some (WSym.tok t)) == some (WSym.tok Tok.s)) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    intro hc
    exact ht (by injection hc)
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, hb2,
    Option.isNone_some, Bool.cond_false, Option.getD_some,
    Function.update_of_ne (by decide : WStk.pbk ≠ WStk.npre), Function.update_self]
  rfl

/-- **The splitting pass**: one transition per token, with a record separator written after each
terminator — and the records land on the backup reversed, so one more pass lays them down in
order. -/
theorem split_run :
    ∀ (ts : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s .npre = ts.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (ts.length + 1) (wcfg .s1 w s)
        (wcfg .s2 w' (Function.update (Function.update s .npre rest) .pbk
          ((splitToks ts).reverse ++ s .pbk))) := by
  intro ts
  induction ts with
  | nil =>
    intro rest w s hs
    refine ⟨{ w with sym := some WSym.sep }, ?_⟩
    have h := step_s1_sep w s rest (by simpa using hs)
    have hd : Function.update (Function.update s .npre rest) .pbk
        ((splitToks []).reverse ++ s .pbk) = Function.update s .npre rest := by
      rw [splitToks, List.reverse_nil, List.nil_append,
        show s WStk.pbk = (Function.update s WStk.npre rest) WStk.pbk from
          (Function.update_of_ne (by decide) ..).symm, upd_id]
    rw [List.length_nil, Nat.zero_add, hd]
    exact RunsTo.one h
  | cons t ts ih =>
    intro rest w s hs
    by_cases ht : t = Tok.s
    · subst ht
      have h1 := step_s1_end w s (ts.map WSym.tok ++ WSym.sep :: rest) (by simpa using hs)
      obtain ⟨w', h2⟩ := ih rest { w with sym := some (WSym.tok Tok.s) }
        (Function.update (Function.update s .npre (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
          (WSym.sep :: WSym.tok Tok.s :: s .pbk))
        (by rw [Function.update_of_ne (by decide), Function.update_self])
      refine ⟨w', ?_⟩
      have hchain := RunsTo.trans (RunsTo.one h1) h2
      have hupd : Function.update (Function.update (Function.update
            (Function.update s .npre (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
            (WSym.sep :: WSym.tok Tok.s :: s .pbk)) .npre rest) .pbk
            ((splitToks ts).reverse ++ (Function.update (Function.update s .npre
              (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
              (WSym.sep :: WSym.tok Tok.s :: s .pbk)) .pbk)
          = Function.update (Function.update s .npre rest) .pbk
            ((splitToks (Tok.s :: ts)).reverse ++ s .pbk) := by
        rw [Function.update_self]
        funext k
        by_cases hk : k = WStk.pbk
        · subst hk
          simp only [Function.update_self, splitToks, ite_true, 
            List.reverse_cons, List.nil_append, List.append_assoc,
            List.cons_append, List.nil_append]
        · by_cases hk2 : k = WStk.npre
          · subst hk2
            simp only [Function.update_of_ne (by decide : WStk.npre ≠ WStk.pbk),
              Function.update_self]
          · simp only [Function.update_of_ne hk, Function.update_of_ne hk2]
      rw [hupd] at hchain
      rw [List.length_cons, show ts.length + 1 + 1 = 1 + (ts.length + 1) from by omega]
      exact hchain
    · have h1 := step_s1_other w s t ht (ts.map WSym.tok ++ WSym.sep :: rest) (by simpa using hs)
      obtain ⟨w', h2⟩ := ih rest { w with sym := some (WSym.tok t) }
        (Function.update (Function.update s .npre (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
          (WSym.tok t :: s .pbk))
        (by rw [Function.update_of_ne (by decide), Function.update_self])
      refine ⟨w', ?_⟩
      have hchain := RunsTo.trans (RunsTo.one h1) h2
      have hupd : Function.update (Function.update (Function.update
            (Function.update s .npre (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk
            (WSym.tok t :: s .pbk)) .npre rest) .pbk
            ((splitToks ts).reverse ++ (Function.update (Function.update s .npre
              (ts.map WSym.tok ++ WSym.sep :: rest)) .pbk (WSym.tok t :: s .pbk)) .pbk)
          = Function.update (Function.update s .npre rest) .pbk
            ((splitToks (t :: ts)).reverse ++ s .pbk) := by
        rw [Function.update_self]
        funext k
        by_cases hk : k = WStk.pbk
        · subst hk
          simp only [Function.update_self, splitToks, ht, ite_false, 
            List.reverse_cons, List.nil_append, List.append_assoc,
            List.cons_append, List.nil_append]
        · by_cases hk2 : k = WStk.npre
          · subst hk2
            simp only [Function.update_of_ne (by decide : WStk.npre ≠ WStk.pbk),
              Function.update_self]
          · simp only [Function.update_of_ne hk, Function.update_of_ne hk2]
      rw [hupd] at hchain
      rw [List.length_cons, show ts.length + 1 + 1 = 1 + (ts.length + 1) from by omega]
      exact hchain

theorem splitToks_num (i : Nat) (ts : List Tok) :
    splitToks (encNat i ++ ts) = (encNat i).map WSym.tok ++ WSym.sep :: splitToks ts := by
  induction i with
  | zero =>
    rw [encNat, List.replicate_zero, List.nil_append, List.singleton_append, splitToks,
      ite_eq_left (rfl : Tok.s = Tok.s)]
    rfl
  | succ n ih =>
    have hu : encNat (n + 1) = Tok.u :: encNat n := by
      rw [encNat, encNat, List.replicate_succ, List.cons_append]
    rw [hu, List.cons_append, splitToks, ite_eq_right (by decide : ¬ (Tok.u = Tok.s)), ih,
      List.map_cons]
    simp only [List.nil_append, List.cons_append]

/-- Peeling one encoded state: its tokens, then the record separator the pass writes. -/
theorem splitToks_state (x : Nat ⊕ Nat) (ts : List Tok) :
    splitToks (encState x ++ ts) = (encState x).map WSym.tok ++ WSym.sep :: splitToks ts := by
  cases x with
  | inl i =>
    rw [encState, List.cons_append, splitToks, ite_eq_right (by decide : ¬ (Tok.l = Tok.s)),
      splitToks_num, List.map_cons]
    simp only [List.nil_append, List.cons_append]
  | inr j =>
    rw [encState, List.cons_append, splitToks, ite_eq_right (by decide : ¬ (Tok.r = Tok.s)),
      splitToks_num, List.map_cons]
    simp only [List.nil_append, List.cons_append]

theorem stateStore_cons (x : Nat ⊕ Nat) (xs : List (Nat ⊕ Nat)) :
    stateStore (x :: xs) = (encState x).map WSym.tok ++ WSym.sep :: stateStore xs := by
  rw [stateStore, List.map_cons, storeSyms_cons, recSyms, ← stateStore, List.append_assoc]
  simp only [List.singleton_append]

/-- **And what the pass writes, on an encoded state list**: exactly the store of records a
lookup reads, one record per state, in order. -/
theorem splitToks_states :
    ∀ (xs : List (Nat ⊕ Nat)), splitToks (xs.flatMap encState) = stateStore xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, splitToks_state, ih, stateStore_cons]

/-! ## Writing one bit per declaration

The lookup's exit reads the mark and comes back here: the bit is its answer, and an absent
declaration's appended record is taken straight back off, so the target store is restored. -/

theorem step_over_bmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.bmark :: xs) :
    TM2.step wProgram (wcfg .over w s)
      = some (wcfg .c4 { w with sym := some WSym.bmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .over) w s) = _
  have hb : ((some WSym.bmark == some WSym.esep) = false) := by decide
  have hb2 : ((some WSym.bmark == some WSym.kmark) = false) := by decide
  have hb3 : ((some WSym.bmark == some WSym.qmark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, hb3, beq_self_eq_true, Bool.cond_true]
  rfl

theorem step_c4_hit (w : WSt) (s : WStk → List WSym) (h : w.hit = true) :
    TM2.step wProgram (wcfg .c4 w s)
      = some (wcfg .c0 w (Function.update s .cbk (bitSym true :: s .cbk))) := by
  show some (TM2.stepAux (wProgram .c4) w s) = _
  simp only [wProgram, TM2.stepAux, h, Bool.cond_true, ite_true, bitSym]
  rfl

theorem step_c4_miss (w : WSt) (s : WStk → List WSym) (h : w.hit = false) :
    TM2.step wProgram (wcfg .c4 w s)
      = some (wcfg .c6 w (Function.update s .cbk (bitSym false :: s .cbk))) := by
  show some (TM2.stepAux (wProgram .c4) w s) = _
  simp only [wProgram, TM2.stepAux, h, Bool.cond_false, Bool.false_eq_true, reduceIte, bitSym]
  rfl

theorem step_c8_nil (w : WSt) (s : WStk → List WSym) (h : s .cand = []) :
    TM2.step wProgram (wcfg .c8 w s) = some (whlt { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .c8) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_c8_other (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.tmark) (hx2 : x ≠ WSym.nmark)
    (hx3 : x ≠ WSym.jmark) (hx4 : x ≠ WSym.amark) (hx5 : x ≠ WSym.ymark)
    (hx6 : x ≠ WSym.zmark) :
    TM2.step wProgram (wcfg .c8 w s) = some (whlt { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .c8) w s) = _
  have hb : ((some x == some WSym.tmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  have hb2 : ((some x == some WSym.nmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx2
  have hb3 : ((some x == some WSym.jmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx3
  have hb4 : ((some x == some WSym.amark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx4
  have hb5 : ((some x == some WSym.ymark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx5
  have hb6 : ((some x == some WSym.zmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx6
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, hb2, hb3, hb4, hb5,
    hb6, Option.isNone_some, Bool.cond_false, Option.getD_some, Function.update_idem,
    Function.update_self]
  rw [← h, upd_id]
  rfl

/-- The writer's return: the slot builder takes over with the mask on the output stack. -/
theorem step_c8_tmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tmark :: xs) :
    TM2.step wProgram (wcfg .c8 w s)
      = some (wcfg .t9 { w with sym := some WSym.tmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .c8) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- And the base layer builder's: the mask becomes a whole store of the layer being built. -/
theorem step_c8_nmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.nmark :: xs) :
    TM2.step wProgram (wcfg .c8 w s)
      = some (wcfg .b13 { w with sym := some WSym.nmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .c8) w s) = _
  have hb : ((some WSym.nmark == some WSym.tmark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- And the target step's: the mask becomes the key a keyed gather selects an entry with. -/
theorem step_c8_jmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.jmark :: xs) :
    TM2.step wProgram (wcfg .c8 w s)
      = some (wcfg .j10 { w with sym := some WSym.jmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .c8) w s) = _
  have hb : ((some WSym.jmark == some WSym.tmark) = false) := by decide
  have hb2 : ((some WSym.jmark == some WSym.nmark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, hb2,
    Option.isNone_some, Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- And the target step's, with a **carried accumulator**: the same return, with the carry flag
written again for the gather's initialization. -/
theorem step_c8_amark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.amark :: xs) :
    TM2.step wProgram (wcfg .c8 w s)
      = some (wcfg .ja0 { w with sym := some WSym.amark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .c8) w s) = _
  have hb : ((some WSym.amark == some WSym.tmark) = false) := by decide
  have hb2 : ((some WSym.amark == some WSym.nmark) = false) := by decide
  have hb3 : ((some WSym.amark == some WSym.jmark) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, hb2, hb3,
    Option.isNone_some, Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The writer's return, parameterized by the mark the frame carries**: the slot builder's, the
base layer builder's, or the target step's — with the identity accumulator or a carried one. The
writer itself is the same program. -/
theorem step_c8_mark (m : WSym) (L : WLbl)
    (hmk : (m = WSym.tmark ∧ L = WLbl.t9) ∨ (m = WSym.nmark ∧ L = WLbl.b13)
      ∨ (m = WSym.jmark ∧ L = WLbl.j10) ∨ (m = WSym.amark ∧ L = WLbl.ja0))
    (w : WSt) (s : WStk → List WSym) (xs : List WSym) (h : s .cand = m :: xs) :
    TM2.step wProgram (wcfg .c8 w s)
      = some (wcfg L { w with sym := some m } (Function.update s .cand xs)) := by
  rcases hmk with ⟨hm, hL⟩ | ⟨hm, hL⟩ | ⟨hm, hL⟩ | ⟨hm, hL⟩
  · subst hm; subst hL; exact step_c8_tmark w s xs h
  · subst hm; subst hL; exact step_c8_nmark w s xs h
  · subst hm; subst hL; exact step_c8_jmark w s xs h
  · subst hm; subst hL; exact step_c8_amark w s xs h

theorem step_dropRec_nil {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = dropRec src self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, dropRec]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_dropRec_sep {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = dropRec src self cont) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.sep :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some WSym.sep } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, dropRec]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_dropRec_other {src : WStk} {self cont L : WLbl}
    (hL : wProgram L = dropRec src self cont) (w : WSt) (s : WStk → List WSym)
    (x : WSym) (hx : x ≠ WSym.sep) (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  have hb : ((some x) == some WSym.sep) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  rw [hL, dropRec]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false]
  rfl

/-- **An append, undone**: the record just prepended is dropped, its separator included. -/
theorem dropRec_run {src : WStk} {self cont : WLbl}
    (hL : wProgram self = dropRec src self cont) :
    ∀ (r : List Tok) (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = r.map WSym.tok ++ WSym.sep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (r.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update s src rest)) := by
  intro r
  induction r with
  | nil =>
    intro rest w s hs
    refine ⟨{ w with sym := some WSym.sep }, ?_⟩
    have h := step_dropRec_sep hL w s rest (by simpa using hs)
    simpa only [List.length_nil, Nat.zero_add] using RunsTo.one h
  | cons t r ih =>
    intro rest w s hs
    have h1 := step_dropRec_other hL w s (WSym.tok t) (by simp) (r.map WSym.tok ++ WSym.sep
      :: rest) (by simpa using hs)
    obtain ⟨w', h2⟩ := ih rest { w with sym := some (WSym.tok t) }
      (Function.update s src (r.map WSym.tok ++ WSym.sep :: rest)) (by rw [Function.update_self])
    refine ⟨w', ?_⟩
    rw [Function.update_idem] at h2
    rw [List.length_cons, show r.length + 1 + 1 = 1 + (r.length + 1) from by omega]
    exact RunsTo.trans (RunsTo.one h1) h2

/-- Tagged indexes are different records: `Encode.encState` is injective, so a control location
and an auxiliary state with the same index never answer each other's lookups. -/
theorem encState_injective : Function.Injective encState := by
  intro a b h
  have ha : decState (encState a ++ ([] : List Tok)) = some (a, ([] : List Tok)) :=
    Proofs.Computability.Pds.Encode.decState_encState a []
  have hb : decState (encState b ++ ([] : List Tok)) = some (b, ([] : List Tok)) :=
    Proofs.Computability.Pds.Encode.decState_encState b []
  rw [h, hb] at ha
  injection ha with ha'
  injection ha' with ha''
  exact ha''.symm

/-- So a declaration's record occurs among the targets' exactly when the declaration occurs
among the targets. -/
theorem mem_stateStore (q : Nat ⊕ Nat) (targets : List (Nat ⊕ Nat)) :
    (encState q ∈ targets.map encState) ↔ q ∈ targets :=
  List.mem_map_of_injective encState_injective

/-- **One declaration's bit.** The declaration goes on the key, the store machine's own
append-if-absent answers whether it occurs among the targets, the bit is written, and the
append — if there was one — is undone, so the target store comes back exactly. -/
theorem bit_run (targets : List (Nat ⊕ Nat)) (q : Nat ⊕ Nat) (qs : List (Nat ⊕ Nat))
    (tl cb : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ insertBound ((stateStore targets).length + (encState q).length + 1)
            (encState q).length (targets.length + 1) + 4 * (encState q).length + 10 ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore targets) []
          (stateStore (q :: qs) ++ WSym.ssep :: tl) cb [] [] [] []))
        (wcfg .c0 w' (wska [] [] (stateStore targets) []
          (stateStore qs ++ WSym.ssep :: tl)
          (bitSym (decide (q ∈ targets)) :: cb) [] [] [] [])) := by
  obtain ⟨w1, h1⟩ := scanRecS_run (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.c0)
    (cont := WLbl.c1) (done := WLbl.c5) rfl (by decide) (encState q)
    (stateStore qs ++ WSym.ssep :: tl) w
    (wska [] [] (stateStore targets) [] (stateStore (q :: qs) ++ WSym.ssep :: tl) cb [] [] []
      []) (by rw [wska_at_cand, stateStore_cons, List.append_assoc, List.cons_append])
  simp only [wska_at_kbk, wska_cand, wska_kbk, List.append_nil] at h1
  have h2 := xfer_run (src := WStk.kbk) (dst := WStk.key) (self := WLbl.c1) (cont := WLbl.c2)
    (upd := fun _ => ({ sym := none, eq := true, hit := false } : WSt)) rfl (by decide)
    ((encState q).map WSym.tok).reverse w1
    (wska [] ((encState q).map WSym.tok).reverse (stateStore targets) []
      (stateStore qs ++ WSym.ssep :: tl) cb [] [] [] []) rfl
  simp only [wska_at_key, wska_kbk, wska_key, List.reverse_reverse, List.append_nil] at h2
  have h3 := step_pushc (k := WStk.cand) (x := WSym.bmark) (L := WLbl.c2) (L' := WLbl.c3) rfl
    ({ sym := none, eq := true, hit := false } : WSt)
    (wska ((encState q).map WSym.tok) [] (stateStore targets) []
      (stateStore qs ++ WSym.ssep :: tl) cb [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h3
  have h4 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.c3) (L' := WLbl.cmp) rfl
    ({ sym := none, eq := true, hit := false } : WSt)
    (wska ((encState q).map WSym.tok) [] (stateStore targets) []
      (WSym.bmark :: (stateStore qs ++ WSym.ssep :: tl)) cb [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h4
  obtain ⟨j5, e5, sy5, hj5, h5⟩ := insert_run (encState q) (targets.map encState)
    (WSym.ssep :: WSym.bmark :: (stateStore qs ++ WSym.ssep :: tl)) cb
  rw [wsk_eq, wsk_eq] at h5
  rw [show keySyms (encState q) = (encState q).map WSym.tok from rfl, ← stateStore] at h5
  obtain ⟨j6, hj6, h6⟩ : ∃ (j6 : Nat), j6 = (encState q).length + 1 ∧
      RunsTo wProgram j6
        (wcfg .loop ⟨sy5, e5, decide (encState q ∈ targets.map encState)⟩
          (wska ((encState q).map WSym.tok) [] (storeSyms (insertRec (encState q)
            (targets.map encState))) []
            (WSym.ssep :: WSym.bmark :: (stateStore qs ++ WSym.ssep :: tl)) cb [] [] [] []))
        (wcfg .next ⟨none, e5, decide (encState q ∈ targets.map encState)⟩
          (wska [] [] (storeSyms (insertRec (encState q) (targets.map encState))) []
            (WSym.ssep :: WSym.bmark :: (stateStore qs ++ WSym.ssep :: tl)) cb [] [] [] [])) := by
    have h := drain_run (src := WStk.key) (self := WLbl.loop) (cont := WLbl.next) rfl
      ((encState q).map WSym.tok) ⟨sy5, e5, decide (encState q ∈ targets.map encState)⟩
      (wska ((encState q).map WSym.tok) [] (storeSyms (insertRec (encState q)
        (targets.map encState))) []
        (WSym.ssep :: WSym.bmark :: (stateStore qs ++ WSym.ssep :: tl)) cb [] [] [] []) rfl
    rw [wska_key, List.length_map] at h
    exact ⟨_, rfl, h⟩
  have h7 := step_next_ssep ⟨none, e5, decide (encState q ∈ targets.map encState)⟩
    [] [] (storeSyms (insertRec (encState q) (targets.map encState))) []
    (WSym.bmark :: (stateStore qs ++ WSym.ssep :: tl)) cb
  rw [wsk_eq, wsk_eq] at h7
  have h8 := step_over_bmark ⟨some WSym.ssep, e5, decide (encState q ∈ targets.map encState)⟩
    (wska [] [] (storeSyms (insertRec (encState q) (targets.map encState))) []
      (WSym.bmark :: (stateStore qs ++ WSym.ssep :: tl)) cb [] [] [] [])
    (stateStore qs ++ WSym.ssep :: tl) (wska_at_cand ..)
  rw [wska_cand] at h8
  have hmem : decide (encState q ∈ targets.map encState) = decide (q ∈ targets) := by
    rw [decide_eq_decide]
    exact mem_stateStore q targets
  rw [hmem] at h5 h6 h7 h8
  by_cases hq : q ∈ targets
  · -- present: the store was not changed
    have hins : insertRec (encState q) (targets.map encState) = targets.map encState := by
      rw [insertRec, ite_eq_left (List.mem_map_of_mem hq)]
    rw [hins, ← stateStore] at h5 h6 h7 h8
    have h9 := step_c4_hit ⟨some WSym.bmark, e5, decide (q ∈ targets)⟩
      (wska [] [] (stateStore targets) [] (stateStore qs ++ WSym.ssep :: tl) cb [] [] [] [])
      (by simp only [hq, decide_true])
    simp only [wska_at_cbk, wska_cbk] at h9
    have c1 := RunsTo.trans h1 h2
    have c2 := RunsTo.trans c1 (RunsTo.one h3)
    have c3 := RunsTo.trans c2 (RunsTo.one h4)
    have c4 := RunsTo.trans c3 h5
    have c5 := RunsTo.trans c4 h6
    have c6 := RunsTo.trans c5 (RunsTo.one h7)
    have c7 := RunsTo.trans c6 (RunsTo.one h8)
    have hchain := RunsTo.trans c7 (RunsTo.one h9)
    rw [show bitSym true = bitSym (decide (q ∈ targets)) from by
      simp only [hq, decide_true]] at hchain
    refine ⟨_, _, ?_, hchain⟩
    · have hmono : insertBound (stateStore targets).length (encState q).length
            (targets.map encState).length
          ≤ insertBound ((stateStore targets).length + (encState q).length + 1)
            (encState q).length (targets.length + 1) := by
        rw [insertBound, insertBound, List.length_map]
        have h := findBound_mono (K := (encState q).length)
          (by omega : (stateStore targets).length
            ≤ (stateStore targets).length + (encState q).length + 1)
          (by omega : targets.length ≤ targets.length + 1)
        omega
      simp only [stateStore, List.length_map, List.length_reverse] at hj5 hmono ⊢
      omega
  · -- absent: the appended record is taken back off
    have hins : insertRec (encState q) (targets.map encState)
        = encState q :: targets.map encState := by
      rw [insertRec, ite_eq_right (fun hc => hq ((mem_stateStore q targets).1 hc))]
    rw [hins] at h5 h6 h7 h8
    have h9 := step_c4_miss ⟨some WSym.bmark, e5, decide (q ∈ targets)⟩
      (wska [] [] (storeSyms (encState q :: targets.map encState)) []
        (stateStore qs ++ WSym.ssep :: tl) cb [] [] [] [])
      (by simp only [hq, decide_false])
    simp only [wska_at_cbk, wska_cbk] at h9
    obtain ⟨w10, h10⟩ := dropRec_run (src := WStk.str) (self := WLbl.c6) (cont := WLbl.c0) rfl
      (encState q) (stateStore targets) ⟨some WSym.bmark, e5, decide (q ∈ targets)⟩
      (wska [] [] (storeSyms (encState q :: targets.map encState)) []
        (stateStore qs ++ WSym.ssep :: tl) (bitSym false :: cb) [] [] [] [])
      (by rw [wska_at_str, storeSyms_cons, recSyms, ← stateStore, List.append_assoc,
        List.singleton_append])
    rw [wska_str] at h10
    have c1 := RunsTo.trans h1 h2
    have c2 := RunsTo.trans c1 (RunsTo.one h3)
    have c3 := RunsTo.trans c2 (RunsTo.one h4)
    have c4 := RunsTo.trans c3 h5
    have c5 := RunsTo.trans c4 h6
    have c6 := RunsTo.trans c5 (RunsTo.one h7)
    have c7 := RunsTo.trans c6 (RunsTo.one h8)
    have c8 := RunsTo.trans c7 (RunsTo.one h9)
    have hchain := RunsTo.trans c8 h10
    rw [show bitSym false = bitSym (decide (q ∈ targets)) from by
      simp only [hq, decide_false]] at hchain
    refine ⟨_, _, ?_, hchain⟩
    · have hmono : insertBound (stateStore targets).length (encState q).length
            (targets.map encState).length
          ≤ insertBound ((stateStore targets).length + (encState q).length + 1)
            (encState q).length (targets.length + 1) := by
        rw [insertBound, insertBound, List.length_map]
        have h := findBound_mono (K := (encState q).length)
          (by omega : (stateStore targets).length
            ≤ (stateStore targets).length + (encState q).length + 1)
          (by omega : targets.length ≤ targets.length + 1)
        omega
      simp only [stateStore, List.length_map, List.length_reverse] at hj5 hmono ⊢
      omega

theorem insertBound_mono3 {S S' K K' N N' : Nat} (hS : S ≤ S') (hK : K ≤ K') (hN : N ≤ N') :
    insertBound S K N ≤ insertBound S' K' N' := by
  have h1 : N * (3 * K + 5) ≤ N' * (3 * K' + 5) := Nat.mul_le_mul hN (by omega)
  simp only [insertBound, findBound]
  omega

/-- **One bit per declaration, in declaration order.** Duplicate declarations are read one
position at a time, so they get equal bits. -/
theorem bits_run (targets : List (Nat ⊕ Nat)) (KQ : Nat) :
    ∀ (qs : List (Nat ⊕ Nat)) (tl cb : List WSym) (w : WSt),
      (∀ q ∈ qs, (encState q).length ≤ KQ) →
      ∃ (j : Nat) (w' : WSt),
        j ≤ qs.length * bitBound (stateStore targets).length KQ targets.length + 1 ∧
        RunsTo wProgram j
          (wcfg .c0 w (wska [] [] (stateStore targets) []
            (stateStore qs ++ WSym.ssep :: tl) cb [] [] [] []))
          (wcfg .c5 w' (wska [] [] (stateStore targets) [] tl
            ((maskSyms (maskFor qs targets)).reverse ++ cb) [] [] [] [])) := by
  intro qs
  induction qs with
  | nil =>
    intro tl cb w _
    refine ⟨1, { w with sym := some WSym.ssep }, by omega, ?_⟩
    have h := step_scanRecS_ssep (src := WStk.cand) (dst := WStk.kbk) (self := WLbl.c0)
      (cont := WLbl.c1) (done := WLbl.c5) (L := WLbl.c0) rfl w
      (wska [] [] (stateStore targets) [] (stateStore [] ++ WSym.ssep :: tl) cb [] [] [] []) tl
      (by rw [wska_at_cand]; rfl)
    rw [wska_cand] at h
    simpa only [maskFor, List.map_nil, maskSyms_nil, List.reverse_nil, List.nil_append]
      using RunsTo.one h
  | cons q qs ih =>
    intro tl cb w hKQ
    obtain ⟨j1, w1, hj1, h1⟩ := bit_run targets q qs tl cb w
    obtain ⟨j2, w2, hj2, h2⟩ := ih tl (bitSym (decide (q ∈ targets)) :: cb) w1
      (fun p hp => hKQ p (List.mem_cons_of_mem q hp))
    refine ⟨j1 + j2, w2, ?_, ?_⟩
    · have hmono : insertBound ((stateStore targets).length + (encState q).length + 1)
            (encState q).length (targets.length + 1) + 4 * (encState q).length + 10
          ≤ bitBound (stateStore targets).length KQ targets.length := by
        have hq := hKQ q (List.mem_cons_self ..)
        have h := insertBound_mono3
          (by omega : (stateStore targets).length + (encState q).length + 1
            ≤ (stateStore targets).length + KQ + 1) hq
          (le_refl (targets.length + 1))
        have h4 : 4 * (encState q).length ≤ 4 * KQ := by omega
        simp only [bitBound]
        omega
      have hlen : (q :: qs).length * bitBound (stateStore targets).length KQ targets.length
          = bitBound (stateStore targets).length KQ targets.length
            + qs.length * bitBound (stateStore targets).length KQ targets.length := by
        rw [List.length_cons, Nat.succ_mul]
        omega
      omega
    · have hchain := RunsTo.trans h1 h2
      rw [show (maskSyms (maskFor (q :: qs) targets)).reverse ++ cb
          = (maskSyms (maskFor qs targets)).reverse
            ++ bitSym (decide (q ∈ targets)) :: cb from by
        rw [maskFor, List.map_cons, ← maskFor, maskSyms_cons, List.reverse_cons,
          List.append_assoc]
        simp only [List.singleton_append]]
      exact hchain

/-- A pass that moves a whole stack, stopping at its end rather than at a mark. -/
theorem scanSeq_run_end {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = scanSeq src dst self cont) (hne : src ≠ dst) :
    ∀ (xs : List WSym), (∀ x ∈ xs, x ≠ WSym.esep) →
      ∀ (w : WSt) (s : WStk → List WSym), s src = xs →
      ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src []) dst
          (xs.reverse ++ s dst))) := by
  intro xs
  induction xs with
  | nil =>
    intro _ w s hs
    refine ⟨{ w with sym := none }, ?_⟩
    have h := RunsTo.one (step_scanSeq_nil hL w s hs)
    have hd : Function.update (Function.update s src []) dst (s dst)
        = s := by
      have hval : (Function.update s src []) dst = s dst :=
        Function.update_of_ne (Ne.symm hne) _ _
      rw [← hval, upd_id, upd_self hs]
    simpa [hd] using h
  | cons x xs ih =>
    intro hxs w s hs
    have hx : x ≠ WSym.esep := hxs x (List.mem_cons_self ..)
    have h1 := step_scanSeq_other hL hne w s x hx xs hs
    set s' := Function.update (Function.update s src xs) dst (x :: s dst) with hs'def
    have hsrc' : s' src = xs := by
      rw [hs'def, Function.update_of_ne hne, Function.update_self]
    have hdst' : s' dst = x :: s dst := by rw [hs'def, Function.update_self]
    obtain ⟨w', h2⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))
      { w with sym := some x } s' hsrc'
    rw [hdst'] at h2
    have heq : Function.update (Function.update s' src []) dst (xs.reverse ++ (x :: s dst))
        = Function.update (Function.update s src []) dst ((x :: xs).reverse ++ s dst) := by
      funext y
      by_cases hy1 : y = dst
      · subst hy1
        simp [List.reverse_cons]
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy1, hs'def]
        · simp [hy1, hy2, hs'def]
    rw [heq] at h2
    refine ⟨w', ?_⟩
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp only [List.length_cons]; omega]
    exact RunsTo.trans (RunsTo.one h1) h2

theorem maskSyms_no_smark (m : List Bool) : ∀ x ∈ maskSyms m, x ≠ WSym.smark := by
  intro x hx
  rw [maskSyms_eq, List.mem_map] at hx
  obtain ⟨b, _, hbx⟩ := hx
  rw [← hbx, bitSym]
  cases b <;> exact fun hc => by simp at hc

theorem maskSyms_no_esep (m : List Bool) : ∀ x ∈ maskSyms m, x ≠ WSym.esep := by
  intro x hx
  rw [maskSyms_eq, List.mem_map] at hx
  obtain ⟨b, _, hbx⟩ := hx
  rw [← hbx, bitSym]
  cases b <;> exact fun hc => by simp at hc

/-- **The mask, written**: one bit per declaration and then the record laid down, with the
target store restored exactly. The accumulator this mask is filed into rides below the bits, so
nothing else moves: the writer stops at its mark. -/
theorem mask_run_cont (states targets : List (Nat ⊕ Nat)) (KQ : Nat) (m : WSym) (L : WLbl)
    (hmk : (m = WSym.tmark ∧ L = WLbl.t9) ∨ (m = WSym.nmark ∧ L = WLbl.b13)
      ∨ (m = WSym.jmark ∧ L = WLbl.j10) ∨ (m = WSym.amark ∧ L = WLbl.ja0))
    (acc rest : List WSym) (w : WSt) (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore targets).length KQ targets.length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore targets) []
          (stateStore states ++ WSym.ssep :: m :: rest) (WSym.esep :: acc) [] []
          [] []))
        (wcfg L w' (wska [] [] (stateStore targets) [] rest acc
          (maskSyms (maskFor states targets) ++ [WSym.sep]) [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := bits_run targets KQ states (m :: rest)
    (WSym.esep :: acc) w hKQ
  have h2 := step_pushc (k := WStk.out) (x := WSym.sep) (L := WLbl.c5) (L' := WLbl.c7) rfl w1
    (wska [] [] (stateStore targets) [] (m :: rest)
      ((maskSyms (maskFor states targets)).reverse ++ WSym.esep :: acc) [] [] [] [])
  simp only [wska_at_out, wska_out] at h2
  obtain ⟨w3, h3⟩ := scanSeq_run (src := WStk.cbk) (dst := WStk.out) (self := WLbl.c7)
    (cont := WLbl.c8) rfl (by decide) (maskSyms (maskFor states targets)).reverse
    (by
      intro x hx
      exact maskSyms_no_esep _ x (List.mem_reverse.1 hx))
    acc w1
    (wska [] [] (stateStore targets) [] (m :: rest)
      ((maskSyms (maskFor states targets)).reverse ++ WSym.esep :: acc) [WSym.sep] [] [] []) rfl
  simp only [wska_at_out, wska_cbk, wska_out, List.reverse_reverse] at h3
  have h4 := step_c8_mark m L hmk { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] [] (stateStore targets) [] (m :: rest) acc
      (maskSyms (maskFor states targets) ++ [WSym.sep]) [] [] []) rest (wska_at_cand ..)
  rw [wska_cand] at h4
  have c1 := RunsTo.trans h1 (RunsTo.one h2)
  have c2 := RunsTo.trans c1 h3
  have hchain := RunsTo.trans c2 (RunsTo.one h4)
  refine ⟨_, _, ?_, hchain⟩
  have hml : (maskSyms (maskFor states targets)).reverse.length = states.length := by
    rw [List.length_reverse, maskSyms_eq, List.length_map, maskFor, List.length_map]
  simp only [maskBound, hml]
  omega

/-- And the standalone version, halting with the mask on the output stack. -/
theorem mask_run (states targets : List (Nat ⊕ Nat)) (KQ : Nat) (tl : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.tmark ∧ x ≠ WSym.nmark ∧ x ≠ WSym.jmark
      ∧ x ≠ WSym.amark ∧ x ≠ WSym.ymark ∧ x ≠ WSym.zmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ maskBound states.length (stateStore targets).length KQ targets.length ∧
      RunsTo wProgram j
        (wcfg .c0 w (wska [] [] (stateStore targets) []
          (stateStore states ++ WSym.ssep :: tl) [] [] [] [] []))
        (whlt w' (wska [] [] (stateStore targets) [] tl []
          (maskSyms (maskFor states targets) ++ [WSym.sep]) [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := bits_run targets KQ states tl [] w hKQ
  simp only [List.append_nil] at h1
  have h2 := step_pushc (k := WStk.out) (x := WSym.sep) (L := WLbl.c5) (L' := WLbl.c7) rfl w1
    (wska [] [] (stateStore targets) [] tl (maskSyms (maskFor states targets)).reverse []
      [] [] [])
  simp only [wska_at_out, wska_out] at h2
  obtain ⟨w3, h3⟩ := scanSeq_run_end (src := WStk.cbk) (dst := WStk.out) (self := WLbl.c7)
    (cont := WLbl.c8) rfl (by decide) (maskSyms (maskFor states targets)).reverse
    (by
      intro x hx
      exact maskSyms_no_esep _ x (List.mem_reverse.1 hx))
    w1
    (wska [] [] (stateStore targets) [] tl (maskSyms (maskFor states targets)).reverse
      [WSym.sep] [] [] []) rfl
  simp only [wska_at_out, wska_cbk, wska_out, List.reverse_reverse] at h3
  obtain ⟨w4, h4⟩ : ∃ w4, TM2.step wProgram
      (wcfg .c8 { sym := none, eq := w3.eq, hit := w3.hit }
        (wska [] [] (stateStore targets) [] tl []
          (maskSyms (maskFor states targets) ++ [WSym.sep]) [] [] []))
      = some (whlt w4 (wska [] [] (stateStore targets) [] tl []
        (maskSyms (maskFor states targets) ++ [WSym.sep]) [] [] [])) := by
    cases tl with
    | nil => exact ⟨_, step_c8_nil _ _ (wska_at_cand ..)⟩
    | cons x xs =>
      exact ⟨_, step_c8_other _ _ x xs (wska_at_cand ..) (htl x (by simp)).1
        (htl x (by simp)).2.1 (htl x (by simp)).2.2.1 (htl x (by simp)).2.2.2.1
        (htl x (by simp)).2.2.2.2.1 (htl x (by simp)).2.2.2.2.2⟩
  have c1 := RunsTo.trans h1 (RunsTo.one h2)
  have c2 := RunsTo.trans c1 h3
  have hchain := RunsTo.trans c2 (RunsTo.one h4)
  refine ⟨_, _, ?_, hchain⟩
  have hml : (maskSyms (maskFor states targets)).reverse.length = states.length := by
    rw [List.length_reverse, maskSyms_eq, List.length_map, maskFor, List.length_map]
  simp only [maskBound, hml]
  omega

theorem stateStore_length :
    ∀ (xs : List (Nat ⊕ Nat)),
      (stateStore xs).length = (xs.flatMap encState).length + xs.length := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [stateStore_cons, List.length_append, List.length_cons, ih, List.flatMap_cons,
      List.length_append, List.length_map, List.length_cons]
    omega

/-- **From an edge's obligation tail to its mask, as one machine run.** The tail is split into
the store of records a lookup reads, and then one bit per declaration is written — the lookup's
own answer. The mask comes out as a record on the output stack; no mask was supplied. -/
theorem tailMask_machine (states targets : List (Nat ⊕ Nat)) (KQ : Nat)
    (tl : List WSym) (w : WSt) (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (htl : ∀ x ∈ tl.head?, x ≠ WSym.tmark ∧ x ≠ WSym.nmark ∧ x ≠ WSym.jmark
      ∧ x ≠ WSym.amark ∧ x ≠ WSym.ymark ∧ x ≠ WSym.zmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ tailMaskBound states.length targets.length (stateStore targets).length KQ ∧
      RunsTo wProgram j
        (wcfg .s0 w (wska [] [] [] [] (stateStore states ++ WSym.ssep :: tl) [] [] []
          (tailSyms targets ++ [WSym.sep]) []))
        (whlt w' (wska [] [] (stateStore targets) [] tl []
          (maskSyms (maskFor states targets) ++ [WSym.sep]) [] [] [])) := by
  have htail : tailSyms targets ++ [WSym.sep]
      = (encNat targets.length).map WSym.tok
        ++ ((targets.flatMap encState).map WSym.tok ++ WSym.sep :: []) := by
    rw [tailSyms, encListWith, List.map_append, List.append_assoc]
  obtain ⟨w1, h1⟩ := dropNum_run (src := WStk.npre) (self := WLbl.s0) (cont := WLbl.s1) rfl
    targets.length ((targets.flatMap encState).map WSym.tok ++ WSym.sep :: []) w
    (wska [] [] [] [] (stateStore states ++ WSym.ssep :: tl) [] [] []
      (tailSyms targets ++ [WSym.sep]) [])
    (by rw [wska_at_npre, htail])
  rw [wska_npre] at h1
  obtain ⟨w2, h2⟩ := split_run (targets.flatMap encState) [] w1
    (wska [] [] [] [] (stateStore states ++ WSym.ssep :: tl) [] [] []
      ((targets.flatMap encState).map WSym.tok ++ WSym.sep :: []) []) (wska_at_npre ..)
  simp only [wska_at_pbk, wska_npre, wska_pbk, List.append_nil, splitToks_states] at h2
  have h3 := xfer_run (src := WStk.pbk) (dst := WStk.str) (self := WLbl.s2) (cont := WLbl.c0)
    (upd := fun _ => ({ sym := none, eq := true, hit := false } : WSt)) rfl (by decide)
    (stateStore targets).reverse w2
    (wska [] [] [] [] (stateStore states ++ WSym.ssep :: tl) [] [] [] []
      (stateStore targets).reverse) rfl
  simp only [wska_at_str, wska_pbk, wska_str, List.reverse_reverse, List.append_nil] at h3
  obtain ⟨j4, w4, hj4, h4⟩ := mask_run states targets KQ tl
    ({ sym := none, eq := true, hit := false } : WSt) hKQ htl
  have c1 := RunsTo.trans h1 h2
  have c2 := RunsTo.trans c1 h3
  have hchain := RunsTo.trans c2 h4
  refine ⟨_, _, ?_, hchain⟩
  have hlen := stateStore_length targets
  have hrev : (stateStore targets).reverse.length = (stateStore targets).length :=
    List.length_reverse ..
  have hmap : ((targets.flatMap encState).map WSym.tok).length
      = (targets.flatMap encState).length := List.length_map ..
  simp only [tailMaskBound, splitBound] at hj4 ⊢
  omega

/-- **The converter, continuing**: the same two passes, handing on to the slot builder with the
mask on the output stack and the slot it is filed into untouched below. -/
theorem tailMask_cont (states targets : List (Nat ⊕ Nat)) (KQ : Nat) (m : WSym) (L : WLbl)
    (hmk : (m = WSym.tmark ∧ L = WLbl.t9) ∨ (m = WSym.nmark ∧ L = WLbl.b13)
      ∨ (m = WSym.jmark ∧ L = WLbl.j10) ∨ (m = WSym.amark ∧ L = WLbl.ja0))
    (rest acc : List WSym) (w : WSt) (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ tailMaskBound states.length targets.length (stateStore targets).length KQ ∧
      RunsTo wProgram j
        (wcfg .s0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: m :: rest) (WSym.esep :: acc) [] []
          (tailSyms targets ++ [WSym.sep]) []))
        (wcfg L w' (wska [] [] (stateStore targets) [] rest acc
          (maskSyms (maskFor states targets) ++ [WSym.sep]) [] [] [])) := by
  have htail : tailSyms targets ++ [WSym.sep]
      = (encNat targets.length).map WSym.tok
        ++ ((targets.flatMap encState).map WSym.tok ++ WSym.sep :: []) := by
    rw [tailSyms, encListWith, List.map_append, List.append_assoc]
  obtain ⟨w1, h1⟩ := dropNum_run (src := WStk.npre) (self := WLbl.s0) (cont := WLbl.s1) rfl
    targets.length ((targets.flatMap encState).map WSym.tok ++ WSym.sep :: []) w
    (wska [] [] [] [] (stateStore states ++ WSym.ssep :: m :: rest)
      (WSym.esep :: acc) [] [] (tailSyms targets ++ [WSym.sep]) [])
    (by rw [wska_at_npre, htail])
  rw [wska_npre] at h1
  obtain ⟨w2, h2⟩ := split_run (targets.flatMap encState) [] w1
    (wska [] [] [] [] (stateStore states ++ WSym.ssep :: m :: rest)
      (WSym.esep :: acc) [] []
      ((targets.flatMap encState).map WSym.tok ++ WSym.sep :: []) []) (wska_at_npre ..)
  simp only [wska_at_pbk, wska_npre, wska_pbk, List.append_nil, splitToks_states] at h2
  have h3 := xfer_run (src := WStk.pbk) (dst := WStk.str) (self := WLbl.s2) (cont := WLbl.c0)
    (upd := fun _ => ({ sym := none, eq := true, hit := false } : WSt)) rfl (by decide)
    (stateStore targets).reverse w2
    (wska [] [] [] [] (stateStore states ++ WSym.ssep :: m :: rest)
      (WSym.esep :: acc) [] [] [] (stateStore targets).reverse) rfl
  simp only [wska_at_str, wska_pbk, wska_str, List.reverse_reverse, List.append_nil] at h3
  obtain ⟨j4, w4, hj4, h4⟩ := mask_run_cont states targets KQ m L hmk acc rest
    ({ sym := none, eq := true, hit := false } : WSt) hKQ
  have c1 := RunsTo.trans h1 h2
  have c2 := RunsTo.trans c1 h3
  have hchain := RunsTo.trans c2 h4
  refine ⟨_, _, ?_, hchain⟩
  have hlen := stateStore_length targets
  have hrev : (stateStore targets).reverse.length = (stateStore targets).length :=
    List.length_reverse ..
  have hmap : ((targets.flatMap encState).map WSym.tok).length
      = (targets.flatMap encState).length := List.length_map ..
  simp only [tailMaskBound, splitBound] at hj4 ⊢
  omega

end Silmaril.Proofs.Computability.Pds.Store
