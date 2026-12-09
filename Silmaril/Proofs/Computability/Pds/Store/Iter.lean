module

public import Silmaril.Proofs.Computability.Pds.Store.Rules
public import Silmaril.Computability.Pds.Saturation.Thms

/-!
# The bounded saturation iteration, on one machine

A round leaves its table on the store stack and, in the frame, the declaration records, the
system's own canonically encoded rule list, the round's mark, the carried count and the trailer —
the next round's entry with only the table region missing. This module writes the turn that
closes that gap: it moves the round's table **into** the frame in order, keeps the one encoded
rule list, and reads one unit of the carried count to decide whether another round follows.

What the loop computes is `Saturation.saturate`: exactly as many rounds as the count carries,
each against the table the previous one left. The fuel is supplied encoded, as data — nothing
here generates it from the raw input, and nothing here claims a fixed point.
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

/-! ## The steps the iteration's turn takes -/

/-- A symbol taken off a stack and dropped. -/
theorem step_pop_drop {src : WStk} {self cont : WLbl}
    (hL : wProgram self = TM2.Stmt.pop src (fun w v => { w with sym := v })
      (TM2.Stmt.goto fun _ => cont))
    (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg self w s)
      = some (wcfg cont { w with sym := some x } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

/-- **One unit of the carried count**, spent: another round follows. -/
theorem step_it3_u (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.u :: xs) :
    TM2.step wProgram (wcfg .it3 w s)
      = some (wcfg .it4 { w with sym := some (WSym.tok Tok.u) }
          (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .it3) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, beq_self_eq_true,
    Bool.cond_true]
  rfl

/-- **The count spent**: the terminator goes back and the iteration stops, the last round's
table left on the store stack. -/
theorem step_it3_s (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.s :: xs) :
    TM2.step wProgram (wcfg .it3 w s)
      = some (wcfg .ith0 { w with sym := some (WSym.tok Tok.s) } s) := by
  show some (TM2.stepAux (wProgram .it3) w s) = _
  have hb : ((some (WSym.tok Tok.s) == some (WSym.tok Tok.u)) = false) := by decide
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Bool.cond_false,
    Option.getD_some, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

/-! ## One turn

The dig is shared: the declaration records and the rule list parked, the round's mark dropped,
and one symbol of the carried count read. What follows it is decided by that symbol. -/

/-- **Another round**: the round's table moved from the store stack into the frame **in order**,
the rule list and the declarations handed back, and the count one unit shorter — the round entry
again, with the store stack empty. -/
theorem iterStep_run (states : List (Nat ⊕ Nat)) (sys : System Nat Nat) (m : Nat)
    (tbl trailer : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ iterDigBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length
          + iterStepBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length tbl.length ∧
      RunsTo wProgram j
        (wcfg .it0 w (wsk [] [] tbl []
          (iterFrame states sys ((encNat (m + 1)).map WSym.tok) trailer) []))
        (wcfg .dv0 w' (wska [] [] [] []
          (iterEntry states sys tbl ((encNat m).map WSym.tok) trailer) [] [] [] [] [])) := by
  rw [wsk, iterFrame, iterEntry]
  set cp := (encListWith encRule sys.rules).map WSym.tok with hcp
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.it0)
    (cont := WLbl.it1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (cp ++ WSym.ssep :: WSym.xmark :: ((encNat (m + 1)).map WSym.tok ++ WSym.ssep :: trailer)) w
    (wska [] [] tbl []
      (stateStore states ++ WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: ((encNat (m + 1)).map WSym.tok ++ WSym.ssep :: trailer))) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.it1)
    (cont := WLbl.it2) rfl (by decide) cp
    (by rw [hcp]; exact map_tok_ne_mark _ WSym.ssep (by intro t hc; exact absurd hc (by simp)))
    (WSym.xmark :: ((encNat (m + 1)).map WSym.tok ++ WSym.ssep :: trailer)) w0
    (wska [] [] tbl (stateStore states).reverse
      (cp ++ WSym.ssep :: WSym.xmark
        :: ((encNat (m + 1)).map WSym.tok ++ WSym.ssep :: trailer)) [] [] [] [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h1
  have h2 := step_pop_drop (src := WStk.cand) (self := WLbl.it2) (cont := WLbl.it3) rfl w1
    (wska [] [] tbl (stateStore states).reverse
      (WSym.xmark :: ((encNat (m + 1)).map WSym.tok ++ WSym.ssep :: trailer)) cp.reverse [] []
      [] []) WSym.xmark ((encNat (m + 1)).map WSym.tok ++ WSym.ssep :: trailer)
    (wska_at_cand ..)
  simp only [wska_cand] at h2
  have h3 := step_it3_u { sym := some WSym.xmark, eq := w1.eq, hit := w1.hit }
    (wska [] [] tbl (stateStore states).reverse
      ((encNat (m + 1)).map WSym.tok ++ WSym.ssep :: trailer) cp.reverse [] [] [] [])
    ((encNat m).map WSym.tok ++ WSym.ssep :: trailer)
    (by rw [wska_at_cand, encNat_succ_map, List.cons_append])
  simp only [wska_cand] at h3
  have h4 := step_push2 (k := WStk.cand) (x := WSym.xmark) (y := WSym.ssep) (L := WLbl.it4)
    (L' := WLbl.it5) rfl { sym := some (WSym.tok Tok.u), eq := w1.eq, hit := w1.hit }
    (wska [] [] tbl (stateStore states).reverse
      ((encNat m).map WSym.tok ++ WSym.ssep :: trailer) cp.reverse [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h4
  obtain ⟨w5, h5⟩ := xfer_cfg (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.it5)
    (cont := WLbl.it6) (upd := fun w => { w with sym := none }) rfl (by decide) cp.reverse
    { sym := some (WSym.tok Tok.u), eq := w1.eq, hit := w1.hit }
    (wska [] [] tbl (stateStore states).reverse
      (WSym.ssep :: WSym.xmark :: ((encNat m).map WSym.tok ++ WSym.ssep :: trailer))
      cp.reverse [] [] [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse] at h5
  have h6 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.it6) (L' := WLbl.it7) rfl
    w5
    (wska [] [] tbl (stateStore states).reverse
      (cp ++ WSym.ssep :: WSym.xmark
        :: ((encNat m).map WSym.tok ++ WSym.ssep :: trailer)) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h6
  obtain ⟨w7, h7⟩ := xfer_cfg (src := WStk.str) (dst := WStk.npre) (self := WLbl.it7)
    (cont := WLbl.it8) (upd := fun w => { w with sym := none }) rfl (by decide) tbl w5
    (wska [] [] tbl (stateStore states).reverse
      (WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: ((encNat m).map WSym.tok ++ WSym.ssep :: trailer))) [] [] [] [] []) rfl
  simp only [wska_at_npre, wska_str, wska_npre, List.append_nil] at h7
  obtain ⟨w8, h8⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.cand) (self := WLbl.it8)
    (cont := WLbl.it9) (upd := fun w => { w with sym := none }) rfl (by decide) tbl.reverse w7
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: ((encNat m).map WSym.tok ++ WSym.ssep :: trailer))) [] [] [] tbl.reverse []) rfl
  simp only [wska_at_cand, wska_npre, wska_cand, List.reverse_reverse] at h8
  have h9 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.it9) (L' := WLbl.it10) rfl
    w8
    (wska [] [] [] (stateStore states).reverse
      (tbl ++ WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: ((encNat m).map WSym.tok ++ WSym.ssep :: trailer))) [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h9
  obtain ⟨w10, h10⟩ := xfer_cfg (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.it10)
    (cont := WLbl.dv0) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse w8
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: (tbl ++ WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: ((encNat m).map WSym.tok ++ WSym.ssep :: trailer)))) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h10
  have c1 := RunsTo.trans h0 (RunsTo.trans h1 (RunsTo.one h2))
  have c2 := RunsTo.trans c1 (RunsTo.trans (RunsTo.one h3) (RunsTo.one h4))
  have c3 := RunsTo.trans c2 (RunsTo.trans h5 (RunsTo.one h6))
  have c4 := RunsTo.trans c3 (RunsTo.trans h7 h8)
  have c5 := RunsTo.trans c4 (RunsTo.trans (RunsTo.one h9) h10)
  refine ⟨_, _, ?_, c5⟩
  have hsm : ((stateStore states).reverse).length = (stateStore states).length :=
    List.length_reverse ..
  have hcpl : cp.reverse.length = cp.length := List.length_reverse ..
  have htb : tbl.reverse.length = tbl.length := List.length_reverse ..
  simp only [iterDigBound, iterStepBound]
  omega

/-! ### The stop's own dispatch

The count found spent, the stop reads the symbol below the count's terminator — the head of what
the frame carries below it. A query's mark there hands the saturated table and the query's regions
on; anything else, including nothing at all, is put back exactly as it was and the machine halts.
Both branches are **one** transition: the pops and the pushes are one statement. -/

theorem step_ith0_nil (w : WSt) (s : WStk → List WSym)
    (h : s .cand = WSym.tok Tok.s :: WSym.ssep :: []) :
    TM2.step wProgram (wcfg .ith0 w s)
      = some (wcfg .ith1 { w with sym := none }
          (Function.update s .cand (WSym.ssep :: WSym.xmark :: WSym.tok Tok.s
            :: WSym.ssep :: []))) := by
  show some (TM2.stepAux (wProgram .ith0) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.tail_cons, List.head?_nil,
    List.tail_nil, Function.update_idem, Function.update_self, Option.isNone_none,
    Bool.cond_true]
  rfl

theorem step_ith0_keep (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.s :: WSym.ssep :: x :: xs) (hx : x ≠ WSym.vmark) :
    TM2.step wProgram (wcfg .ith0 w s)
      = some (wcfg .ith1 { w with sym := some x }
          (Function.update s .cand (WSym.ssep :: WSym.xmark :: WSym.tok Tok.s
            :: WSym.ssep :: x :: xs))) := by
  show some (TM2.stepAux (wProgram .ith0) w s) = _
  have hb : ((some x == some WSym.vmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons,
    Function.update_idem, Function.update_self, Option.isNone_some, Bool.cond_false, hb]
  rfl

theorem step_ith0_vmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.tok Tok.s :: WSym.ssep :: WSym.vmark :: xs) :
    TM2.step wProgram (wcfg .ith0 w s)
      = some (wcfg .qc0 { w with sym := some WSym.vmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .ith0) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons,
    Function.update_idem, Function.update_self, beq_self_eq_true, Bool.cond_true]
  rfl

/-- **The dig, to the stop's own dispatch.** The declaration records and the rule list parked, the
round's mark dropped and the count found spent — what follows is the dispatch. -/
theorem iterDig_run (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (tbl trailer : List WSym) (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (iterDigBound (stateStore states).length
          ((encListWith encRule sys.rules).map WSym.tok).length)
        (wcfg .it0 w (wsk [] [] tbl []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) []))
        (wcfg .ith0 w' (wska [] [] tbl (stateStore states).reverse
          (WSym.tok Tok.s :: WSym.ssep :: trailer)
          ((encListWith encRule sys.rules).map WSym.tok).reverse [] [] [] [])) := by
  rw [wsk, iterFrame]
  set cp := (encListWith encRule sys.rules).map WSym.tok with hcp
  obtain ⟨w0, h0⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.it0)
    (cont := WLbl.it1) rfl (by decide) (stateStore states) (storeSyms_no_ssep _)
    (cp ++ WSym.ssep :: WSym.xmark :: ((encNat 0).map WSym.tok ++ WSym.ssep :: trailer)) w
    (wska [] [] tbl []
      (stateStore states ++ WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: ((encNat 0).map WSym.tok ++ WSym.ssep :: trailer))) [] [] [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h0
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.it1)
    (cont := WLbl.it2) rfl (by decide) cp
    (by rw [hcp]; exact map_tok_ne_mark _ WSym.ssep (by intro t hc; exact absurd hc (by simp)))
    (WSym.xmark :: ((encNat 0).map WSym.tok ++ WSym.ssep :: trailer)) w0
    (wska [] [] tbl (stateStore states).reverse
      (cp ++ WSym.ssep :: WSym.xmark
        :: ((encNat 0).map WSym.tok ++ WSym.ssep :: trailer)) [] [] [] [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h1
  have h2 := step_pop_drop (src := WStk.cand) (self := WLbl.it2) (cont := WLbl.it3) rfl w1
    (wska [] [] tbl (stateStore states).reverse
      (WSym.xmark :: ((encNat 0).map WSym.tok ++ WSym.ssep :: trailer)) cp.reverse [] [] []
      []) WSym.xmark ((encNat 0).map WSym.tok ++ WSym.ssep :: trailer) (wska_at_cand ..)
  simp only [wska_cand] at h2
  have hz : (encNat 0).map WSym.tok ++ WSym.ssep :: trailer
      = WSym.tok Tok.s :: WSym.ssep :: trailer := by
    rw [encNat_zero_map, List.singleton_append]
  rw [hz] at h2
  have h3 := step_it3_s { sym := some WSym.xmark, eq := w1.eq, hit := w1.hit }
    (wska [] [] tbl (stateStore states).reverse
      (WSym.tok Tok.s :: WSym.ssep :: trailer) cp.reverse [] [] [] [])
    (WSym.ssep :: trailer) (wska_at_cand ..)
  have c1 := RunsTo.trans h0 (RunsTo.trans h1 (RunsTo.one h2))
  have hcount : (stateStore states).length + 1 + ((cp.length + 1) + 1) + 1
      = iterDigBound (stateStore states).length cp.length := by
    simp only [iterDigBound]
    omega
  exact ⟨_, hcount ▸ RunsTo.trans c1 (RunsTo.one h3)⟩

/-- **The count spent**: the frame handed back exactly as it came, and the machine halts with the
last round's table on the store stack. The dispatch below the count's terminator finds no query
mark — which is what `htr` says — so the symbol goes back untouched. -/
theorem iterStop_run (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (tbl trailer : List WSym) (w : WSt)
    (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ iterDigBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length
          + iterStopBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length ∧
      RunsTo wProgram j
        (wcfg .it0 w (wsk [] [] tbl []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) []))
        (whlt w' (wsk [] [] tbl []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) := by
  rw [wsk, iterFrame]
  set cp := (encListWith encRule sys.rules).map WSym.tok with hcp
  have hz : (encNat 0).map WSym.tok ++ WSym.ssep :: trailer
      = WSym.tok Tok.s :: WSym.ssep :: trailer := by
    rw [encNat_zero_map, List.singleton_append]
  obtain ⟨w1, hdig⟩ := iterDig_run states sys tbl trailer w
  rw [wsk, iterFrame, ← hcp] at hdig
  obtain ⟨wd, hd⟩ : ∃ wd, TM2.step wProgram (wcfg .ith0 w1
      (wska [] [] tbl (stateStore states).reverse
        (WSym.tok Tok.s :: WSym.ssep :: trailer) cp.reverse [] [] [] []))
      = some (wcfg .ith1 wd (wska [] [] tbl (stateStore states).reverse
        (WSym.ssep :: WSym.xmark :: WSym.tok Tok.s :: WSym.ssep :: trailer)
        cp.reverse [] [] [] [])) := by
    cases trailer with
    | nil =>
      have h := step_ith0_nil w1
        (wska [] [] tbl (stateStore states).reverse
          (WSym.tok Tok.s :: WSym.ssep :: []) cp.reverse [] [] [] []) (wska_at_cand ..)
      rw [wska_cand] at h
      exact ⟨_, h⟩
    | cons x xs =>
      have h := step_ith0_keep w1
        (wska [] [] tbl (stateStore states).reverse
          (WSym.tok Tok.s :: WSym.ssep :: x :: xs) cp.reverse [] [] [] []) x xs
        (wska_at_cand ..) (htr x (by simp))
      rw [wska_cand] at h
      exact ⟨_, h⟩
  obtain ⟨w5, h5⟩ := xfer_cfg (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.ith1)
    (cont := WLbl.ith2) (upd := fun w => { w with sym := none }) rfl (by decide) cp.reverse wd
    (wska [] [] tbl (stateStore states).reverse
      (WSym.ssep :: WSym.xmark :: WSym.tok Tok.s :: WSym.ssep :: trailer)
      cp.reverse [] [] [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse] at h5
  have h6 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.ith2) (L' := WLbl.ith3) rfl
    w5
    (wska [] [] tbl (stateStore states).reverse
      (cp ++ WSym.ssep :: WSym.xmark :: WSym.tok Tok.s :: WSym.ssep :: trailer)
      [] [] [] [] [])
  simp only [wska_at_cand, wska_cand] at h6
  obtain ⟨w7, h7⟩ := xfer_cfg (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.ith3)
    (cont := WLbl.ith4) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse w5
    (wska [] [] tbl (stateStore states).reverse
      (WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: WSym.tok Tok.s :: WSym.ssep :: trailer)) [] [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h7
  have h8 := step_hlt (L := WLbl.ith4) rfl w7
    (wska [] [] tbl []
      (stateStore states ++ WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: WSym.tok Tok.s :: WSym.ssep :: trailer)) [] [] [] [] [])
  have c2 := RunsTo.trans hdig (RunsTo.one hd)
  have c3 := RunsTo.trans c2 (RunsTo.trans h5 (RunsTo.one h6))
  have c4 := RunsTo.trans c3 (RunsTo.trans h7 (RunsTo.one h8))
  rw [hz]
  refine ⟨_, _, ?_, c4⟩
  have hsm : ((stateStore states).reverse).length = (stateStore states).length :=
    List.length_reverse ..
  have hcpl : cp.reverse.length = cp.length := List.length_reverse ..
  simp only [iterDigBound, iterStopBound]
  omega

/-- **And the count spent with a query's mark below it**: the mark is consumed and the saturated
table, the declaration records, the spent rule list and the query's own regions are handed to the
query's transfer instead of the machine halting. One transition past the dig. -/
theorem iterStop_cont (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (tbl trailer : List WSym) (w : WSt) :
    ∃ (w' : WSt),
      RunsTo wProgram (iterDigBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length + 1)
        (wcfg .it0 w (wsk [] [] tbl []
          (iterFrame states sys ((encNat 0).map WSym.tok) (WSym.vmark :: trailer)) []))
        (wcfg .qc0 w' (wska [] [] tbl (stateStore states).reverse trailer
          ((encListWith encRule sys.rules).map WSym.tok).reverse [] [] [] [])) := by
  obtain ⟨w1, hdig⟩ := iterDig_run states sys tbl (WSym.vmark :: trailer) w
  have hd := step_ith0_vmark w1
    (wska [] [] tbl (stateStore states).reverse
      (WSym.tok Tok.s :: WSym.ssep :: WSym.vmark :: trailer)
      ((encListWith encRule sys.rules).map WSym.tok).reverse [] [] [] []) trailer
    (wska_at_cand ..)
  rw [wska_cand] at hd
  exact ⟨_, RunsTo.trans hdig (RunsTo.one hd)⟩

/-! ## The whole iteration

One dig, one rebuild, one whole round and the union loop's own dispatch per unit of the carried
count, then the count found spent. The charge `RD` and the record bound `TB` are **uniform** over
the rounds: `roundRuns` is assumed for every table the iteration reaches, which is what makes the
loop's own bound a product. -/

/-- **One round's run, from the round theorem.** This is how a caller discharges `roundRuns` for
a table: `satRound_machine`'s own conclusion, with the round's charge and the table's record
bound supplied as caps for the candidate lists the round can produce. -/
theorem roundRuns_of_satRound (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (B : Automaton (Nat ⊕ Nat) Nat) (RB SC HD W RD TB : Nat) (trailer : List WSym)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states B RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD)
    (hesW : ∀ x ∈ B.edges, (encEdge x).length ≤ W)
    (hcs : ∀ r ∈ sys.rules, ∀ T ∈ Obligation.ruleSets states B r,
      (encEdge ⟨Sum.inl r.source, r.pop, T⟩).length ≤ W)
    (hstates : ∀ e ∈ B.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (hnd : B.edges.Nodup)
    (hRD : ∀ cs : List (Edge (Nat ⊕ Nat) Nat),
      (∀ e, e ∈ cs ↔ e ∈ Saturation.satCandidates states sys B) →
      satRoundBound (stateStore states).length (edgeStore B.edges).length
          ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
          (sys.rules.length * SC) RB sys.rules.length
          ((encListWith encRule sys.rules).map WSym.tok).length W B.edges.length cs.length
        ≤ RD)
    (hTB : ∀ cs : List (Edge (Nat ⊕ Nat) Nat),
      (∀ e, e ∈ cs ↔ e ∈ Saturation.satCandidates states sys B) →
      (edgeStore (insertAll cs B.edges)).length ≤ TB) :
    roundRuns states sys RD TB trailer B := by
  intro fuel w
  obtain ⟨j, w', es, cands, hj, hrun, hmem, hndes, hmemc, hes⟩ :=
    satRound_machine states B sys RB SC HD W (fuel ++ WSym.ssep :: trailer) w hrule hHD hesW hcs
      hstates hroots
  refine ⟨j, w', es, Nat.le_trans hj (hRD cands hmemc), ?_, hmem, hndes hnd, ?_⟩
  · rw [iterEntry, iterFrame, wsk]
    exact hrun
  · rw [hes]
    exact hTB cands hmemc

/-- **The rounds alone.** For an arbitrary carried count, the machine runs exactly that many
rounds — each against the table the previous one left, read from the frame as its own snapshot —
and comes back to the iteration's own entry with the count spent. What follows is the stop's
dispatch, which is where the halt and the query's handoff part company.

What it leaves denotes `Saturation.saturate states sys B k`, member for member. The invariant is
stated for an arbitrary table and an arbitrary count, which is what makes it an induction. -/
theorem satIter_rounds (states : List (Nat ⊕ Nat)) (sys : System Nat Nat) (RD TB : Nat)
    (trailer : List WSym) (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB trailer B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩) :
    ∀ (k : Nat) (B : Automaton (Nat ⊕ Nat) Nat) (w : WSt), P B → B.edges.Nodup →
      (edgeStore B.edges).length ≤ TB →
      ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
        j ≤ satRoundsBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length TB RD k ∧
        RunsTo wProgram j
          (wcfg .it0 w (wsk [] [] (edgeStore B.edges) []
            (iterFrame states sys ((encNat k).map WSym.tok) trailer) []))
          (wcfg .it0 w' (wsk [] [] (edgeStore es) []
            (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) ∧
        (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys B k).edges) ∧
        es.Nodup ∧ (edgeStore es).length ≤ TB := by
  intro k
  induction k with
  | zero =>
    intro B w _ hnd hTB
    refine ⟨0, w, B.edges, ?_, RunsTo.refl .., fun x => Iff.rfl, hnd, hTB⟩
    simp only [satRoundsBound, Nat.zero_mul, Nat.le_refl]
  | succ m ih =>
    intro B w hB hnd hTB
    obtain ⟨j1, w1, hj1, h1⟩ := iterStep_run states sys m (edgeStore B.edges) trailer w
    obtain ⟨j2, w2, es1, hj2, h2, hmem1, hnd1, hTB1⟩ := hruns B hB ((encNat m).map WSym.tok) w1
    rw [wsk] at h2
    have h3 := step_over_imark w2
      (wska [] [] (edgeStore es1) []
        (WSym.imark :: iterFrame states sys ((encNat m).map WSym.tok) trailer) [] [] [] [] [])
      (iterFrame states sys ((encNat m).map WSym.tok) trailer) (wska_at_cand ..)
    simp only [wska_cand] at h3
    obtain ⟨j4, w4, es, hj4, h4, hmem, hnde, hTBe⟩ :=
      ih ⟨es1, B.final⟩ { sym := some WSym.imark, eq := w2.eq, hit := w2.hit }
        (hclosed B es1 hB hmem1 hnd1 hTB1) hnd1 hTB1
    rw [wsk] at h4
    refine ⟨j1 + (j2 + (1 + j4)), w4, es, ?_, ?_, ?_, hnde, hTBe⟩
    · have hmono : iterStepBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length (edgeStore B.edges).length
          ≤ iterStepBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length TB := by
        simp only [iterStepBound]
        omega
      simp only [satRoundsBound, Nat.succ_mul] at hj4 ⊢
      omega
    · rw [wsk]
      exact RunsTo.trans h1 (RunsTo.trans h2 (RunsTo.trans (RunsTo.one h3) h4))
    · intro x
      rw [hmem, Saturation.saturate_succ_shift m B]
      exact Saturation.saturate_mem_congr m (fun y => hmem1 y) x

/-- **The bounded iteration.** For an arbitrary carried count, the machine runs exactly that many
rounds — each against the table the previous one left, read from the frame as its own snapshot —
and halts with the last round's table on the store stack and the frame, the one encoded rule list
and the trailer handed back exactly as they came.

What it leaves denotes `Saturation.saturate states sys B k`, member for member. The invariant is
stated for an arbitrary table and an arbitrary count, which is what makes it an induction. -/
theorem satIter_loop (states : List (Nat ⊕ Nat)) (sys : System Nat Nat) (RD TB : Nat)
    (trailer : List WSym) (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark)
    (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB trailer B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩) :
    ∀ (k : Nat) (B : Automaton (Nat ⊕ Nat) Nat) (w : WSt), P B → B.edges.Nodup →
      (edgeStore B.edges).length ≤ TB →
      ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
        j ≤ satIterBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length TB RD k ∧
        RunsTo wProgram j
          (wcfg .it0 w (wsk [] [] (edgeStore B.edges) []
            (iterFrame states sys ((encNat k).map WSym.tok) trailer) []))
          (whlt w' (wsk [] [] (edgeStore es) []
            (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) ∧
        (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys B k).edges) ∧
        es.Nodup ∧ (edgeStore es).length ≤ TB := by
  intro k B w hB hnd hTB
  obtain ⟨j1, w1, es, hj1, h1, hmem, hnde, hTBe⟩ :=
    satIter_rounds states sys RD TB trailer P hruns hclosed k B w hB hnd hTB
  obtain ⟨j2, w2, hj2, h2⟩ := iterStop_run states sys (edgeStore es) trailer w1 htr
  refine ⟨j1 + j2, w2, es, ?_, RunsTo.trans h1 h2, hmem, hnde, hTBe⟩
  simp only [satIterBound, satRoundsBound] at hj1 ⊢
  omega

/-- **The iteration, from the input table.** The count is supplied **encoded**, as data on the
frame: this theorem runs exactly as many rounds as that count carries, and says nothing about
where the count came from. Generating it from the raw input is a different obligation, and it is
not discharged here. -/
theorem satIter_machine (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (RD TB k : Nat) (trailer : List WSym) (w : WSt)
    (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark)
    (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB trailer B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩)
    (hA : P A) (hnd : A.edges.Nodup) (hTB : (edgeStore A.edges).length ≤ TB) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ satIterBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length TB RD k ∧
      RunsTo wProgram j
        (wcfg .it0 w (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys ((encNat k).map WSym.tok) trailer) []))
        (whlt w' (wsk [] [] (edgeStore es) []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A k).edges) ∧
      es.Nodup ∧ (edgeStore es).length ≤ TB :=
  satIter_loop states sys RD TB trailer htr P hruns hclosed k A w hA hnd hTB

/-- **And a sufficient count needs no stability test.** If the rounds have stopped changing the
table by round `k` — which is what a fixed sufficient bound buys — then what the machine leaves is
that fixed point, member for member: another round adds nothing.

This is a conditional statement about `Saturation.saturate`: it assumes the stability, it does not
decide it, and it is not a reachability or acceptance claim. -/
theorem satIter_fixed (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (k : Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (hes : ∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A k).edges)
    (hstable : ∀ x ∈ (Saturation.satStep states sys (Saturation.saturate states sys A k)).edges,
      x ∈ (Saturation.saturate states sys A k).edges) :
    ∀ (n : Nat) (x : Edge (Nat ⊕ Nat) Nat),
      x ∈ (Saturation.saturate states sys A (k + n)).edges → x ∈ es := by
  intro n
  induction n with
  | zero => intro x h; exact (hes x).2 h
  | succ n ih =>
    intro x h
    have hstep : Saturation.saturate states sys A (k + (n + 1))
        = Saturation.satStep states sys (Saturation.saturate states sys A (k + n)) := rfl
    rw [hstep] at h
    have hsub : ∀ y, y ∈ (Saturation.saturate states sys A (k + n)).edges
        → y ∈ (Saturation.saturate states sys A k).edges := by
      intro y hy
      exact (hes y).1 (ih y hy)
    have hmono : ∀ y, y ∈ (Saturation.saturate states sys A k).edges
        → y ∈ (Saturation.saturate states sys A (k + n)).edges := by
      intro y hy
      rw [Saturation.saturate_add n k A]
      exact Saturation.edges_subset_saturate n y hy
    have hcong := Saturation.satStep_mem_congr (states := states) (s := sys)
      (B := Saturation.saturate states sys A (k + n))
      (C := Saturation.saturate states sys A k)
      (fun y => ⟨fun hy => hsub y hy, fun hy => hmono y hy⟩) x
    exact (hes x).2 (hstable x (hcong.1 h))

/-- **At the finite-universe bound, what the machine leaves is the fixed point.** The edge
universe over the declared states and the system's letters is finite, and
`Saturation.satClosed_saturate_of_le` says every round at or past
`|states| · (|letters| · 2 ^ |states|)` is saturated for the system. Run the iteration with that
many rounds carried and the table it halts with denotes a `Saturation.SatClosed` automaton, member
for member — so no stability test is needed, which is the point of having a valid fixed bound.

This bounds **rounds**. It is not a time bound, not a reachability claim and not a
complexity-class claim: the fuel is still supplied encoded, and the work inside a round is
charged separately by `RD`. -/
theorem satIter_satClosed (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (RD TB K : Nat)
    (trailer : List WSym) (w : WSt) (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark)
    (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B → roundRuns states sys RD TB trailer B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩)
    (hA : P A) (hnd : A.edges.Nodup) (hTB : (edgeStore A.edges).length ≤ TB)
    (huniv : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (hK : states.length * (letters.length * 2 ^ states.length) ≤ K) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ satIterBound (stateStore states).length
            ((encListWith encRule sys.rules).map WSym.tok).length TB RD K ∧
      RunsTo wProgram j
        (wcfg .it0 w (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys ((encNat K).map WSym.tok) trailer) []))
        (whlt w' (wsk [] [] (edgeStore es) []
          (iterFrame states sys ((encNat 0).map WSym.tok) trailer) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A K).edges) ∧
      Saturation.SatClosed sys (Saturation.saturate states sys A K) ∧
      es.Nodup ∧ (edgeStore es).length ≤ TB := by
  obtain ⟨j, w', es, hj, hrun, hmem, hnde, hTBe⟩ :=
    satIter_machine states sys A RD TB K trailer w htr P hruns hclosed hA hnd hTB
  exact ⟨j, w', es, hj, hrun, hmem,
    Saturation.satClosed_saturate_of_le hnd huniv hsource hpop hroots hK, hnde, hTBe⟩

end Silmaril.Proofs.Computability.Pds.Store

end
