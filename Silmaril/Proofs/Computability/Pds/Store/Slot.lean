module

public import Silmaril.Proofs.Computability.Pds.Store.Mask

/-!
# One declaration's slot of edge masks, from the frozen store

The mask writer of [the converter](Mask.lean) turns **one** encoded obligation tail into a mask.
This module drives it over the frozen edge store: the generation scan matches the complete head
`edgeHead q γ` — which is `Obligation.edgesFrom` — and leaves the matching records' tails; the
slot builder then converts them one at a time and files the masks into one serialized slot.

Nothing is dispatched from Lean, and no mask is supplied. The unconsumed tails, the frozen table
and the slot being built all ride in a **protected frame** on the candidate stack across each
conversion, because the lookup the writer reuses frames every other stack; the declaration
records are duplicated per tail, so each conversion consumes a copy and the frame keeps the
original.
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

/-! ## The dispatches -/

/-- The generation scan's handover, diverted: the slot builder's mark sends it here. -/
theorem step_gmv_mark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.gmark :: xs) :
    TM2.step wProgram (wcfg .gmv w s)
      = some (wcfg .u0 { w with sym := some WSym.gmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .gmv) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, beq_self_eq_true,
    Bool.cond_true]
  rfl

/-- The tails' look: another tail, or the end of them. -/
theorem step_t1_dmark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cand = WSym.dmark :: xs) :
    TM2.step wProgram (wcfg .t1 w s)
      = some (wcfg .e0 { w with sym := some WSym.dmark } (Function.update s .cand xs)) := by
  show some (TM2.stepAux (wProgram .t1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

theorem step_t1_other (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cand = x :: xs) (hx : x ≠ WSym.dmark) :
    TM2.step wProgram (wcfg .t1 w s) = some (wcfg .t2 { w with sym := some x } s) := by
  show some (TM2.stepAux (wProgram .t1) w s) = _
  have hb : ((some x == some WSym.dmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_idem, Function.update_self]
  rw [← h, upd_id]
  rfl

theorem step_e1 (w : WSt) (s : WStk → List WSym) (x : WSym) (xs : List WSym)
    (h : s .cbk = x :: xs) :
    TM2.step wProgram (wcfg .e1 w s)
      = some (wcfg .e2 { w with sym := some x } (Function.update s .cbk xs)) := by
  show some (TM2.stepAux (wProgram .e1) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

/-- **The slot run's exit, with nothing underneath**: the one slot was all that was asked for,
and the machine halts with it. -/
theorem step_e6_nil (w : WSt) (s : WStk → List WSym) (h : s .cbk = []) :
    TM2.step wProgram (wcfg .e6 w s) = some (whlt { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram .e6) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

/-- **The slot run's exit, with the driver's mark underneath**: the per-declaration driver takes
over, with the mark spent and a mark left where the driver looks for a slot to file. -/
theorem step_e6_smark (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s .cbk = WSym.smark :: xs) :
    TM2.step wProgram (wcfg .e6 w s)
      = some (wcfg .p0 { w with sym := some WSym.smark }
          (Function.update (Function.update s .cbk xs) .out (WSym.smark :: s .out))) := by
  show some (TM2.stepAux (wProgram .e6) w s) = _
  simp only [wProgram, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rw [Function.update_of_ne (by decide : WStk.out ≠ WStk.cbk)]
  rfl

/-! ## Moving a stack down to a mark

`scanUntil` is `xfer` that stops at a mark and pushes it back, so a mark at the **bottom** of a
stack survives the pass that empties the rest of it. That is what carries a continuation through
a run that drains the stack it rides on. -/

theorem step_scanUntil_nil {m : WSym} {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanUntil m src dst self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanUntil]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_scanUntil_mark {m : WSym} {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanUntil m src dst self cont) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = m :: xs) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := some m } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanUntil]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true, Function.update_idem,
    Function.update_self]
  rw [← h, upd_id]
  rfl

theorem step_scanUntil_other {m : WSym} {src dst : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanUntil m src dst self cont) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (x : WSym) (hx : x ≠ m) (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x }
          (Function.update (Function.update s src xs) dst (x :: s dst))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanUntil]
  have hb : ((some x == some m) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false, Option.getD_some]
  rw [Function.update_of_ne (Ne.symm hne)]
  rfl

/-- **The pass**: one transition a symbol and one to meet the mark — or to find the stack empty,
which is the same cost. What is below the mark is untouched, and the mark is still there. -/
theorem scanUntil_run {m : WSym} {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = scanUntil m src dst self cont) (hne : src ≠ dst) :
    ∀ (xs ys : List WSym) (w : WSt) (s : WStk → List WSym), s src = xs ++ ys →
      (∀ x ∈ xs, x ≠ m) → (∀ y ∈ ys.head?, y = m) →
      RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont { w with sym := ys.head? }
          (Function.update (Function.update s src ys) dst (xs.reverse ++ s dst))) := by
  intro xs
  induction xs with
  | nil =>
    intro ys w s hs _ hys
    rw [List.nil_append] at hs
    cases ys with
    | nil =>
      rw [List.length_nil, List.reverse_nil, List.nil_append, upd_self hs, upd_id]
      exact RunsTo.one (step_scanUntil_nil hL w s hs)
    | cons y ys' =>
      have hy : y = m := hys y (by simp)
      have hs2 : s src = m :: ys' := by rw [← hy]; exact hs
      have he : Function.update (Function.update s src (y :: ys')) dst
          (([] : List WSym).reverse ++ s dst) = s := by
        rw [List.reverse_nil, List.nil_append, ← hs, upd_id, upd_id]
      rw [List.length_nil, he, hy]
      exact RunsTo.one (step_scanUntil_mark hL w s ys' hs2)
  | cons x xs ih =>
    intro ys w s hs hx hys
    rw [List.cons_append] at hs
    have h1 := step_scanUntil_other hL hne w s x (hx x (List.mem_cons_self ..)) (xs ++ ys) hs
    have hs' : (Function.update (Function.update s src (xs ++ ys)) dst (x :: s dst)) src
        = xs ++ ys := by
      rw [Function.update_of_ne hne, Function.update_self]
    have h2 := ih ys { w with sym := some x }
      (Function.update (Function.update s src (xs ++ ys)) dst (x :: s dst)) hs'
      (fun y hy => hx y (List.mem_cons_of_mem x hy)) hys
    have hd : (Function.update (Function.update s src (xs ++ ys)) dst (x :: s dst)) dst
        = x :: s dst := Function.update_self ..
    rw [hd] at h2
    have heq : Function.update (Function.update (Function.update
          (Function.update s src (xs ++ ys)) dst (x :: s dst)) src ys)
            dst (xs.reverse ++ (x :: s dst))
        = Function.update (Function.update s src ys) dst ((x :: xs).reverse ++ s dst) := by
      funext y
      by_cases hy1 : y = dst
      · subst hy1
        simp [List.reverse_cons]
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy1]
        · simp [hy1, hy2]
    rw [heq] at h2
    have := RunsTo.trans (RunsTo.one h1) h2
    rw [List.length_cons]
    exact (by omega : 1 + (xs.length + 1) = xs.length + 1 + 1) ▸ this

/-! ## Duplicating the declaration records -/

theorem step_scanStore2_nil {src d1 d2 : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanStore2 src d1 d2 self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg L w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanStore2]
  simp only [TM2.stepAux, h, List.head?_nil, List.tail_nil]
  rw [upd_self h]
  rfl

theorem step_scanStore2_ssep {src d1 d2 : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanStore2 src d1 d2 self cont) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.ssep :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg cont { w with sym := some .ssep } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  rw [hL, scanStore2]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons]
  rfl

theorem step_scanStore2_other {src d1 d2 : WStk} {self cont L : WLbl}
    (hL : wProgram L = scanStore2 src d1 d2 self cont) (hne1 : src ≠ d1) (hne2 : src ≠ d2)
    (hne3 : d1 ≠ d2) (w : WSt) (s : WStk → List WSym) (x : WSym) (hx : x ≠ WSym.ssep)
    (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg L w s)
      = some (wcfg self { w with sym := some x }
          (Function.update (Function.update (Function.update s src xs) d1 (x :: s d1)) d2
            (x :: s d2))) := by
  show some (TM2.stepAux (wProgram L) w s) = _
  have hb : ((some x) == some WSym.ssep) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  rw [hL, scanStore2]
  simp only [TM2.stepAux, h, List.head?_cons, List.tail_cons, hb, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_of_ne (Ne.symm hne1),
    Function.update_of_ne (Ne.symm hne2), Function.update_of_ne (Ne.symm hne3)]
  rfl

/-- **The declaration records, duplicated**: one copy for the frame, one for the mask writer to
consume, in one pass. -/
theorem scanStore2_run {src d1 d2 : WStk} {self cont : WLbl}
    (hL : wProgram self = scanStore2 src d1 d2 self cont) (hne1 : src ≠ d1) (hne2 : src ≠ d2)
    (hne3 : d1 ≠ d2) :
    ∀ (xs : List WSym), (∀ x ∈ xs, x ≠ WSym.ssep) →
      ∀ (rest : List WSym) (w : WSt) (s : WStk → List WSym),
      s src = xs ++ WSym.ssep :: rest →
      ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update (Function.update s src rest) d1
          (xs.reverse ++ s d1)) d2 (xs.reverse ++ s d2))) := by
  intro xs
  induction xs with
  | nil =>
    intro _ rest w s hs
    refine ⟨{ w with sym := some .ssep }, ?_⟩
    have h := RunsTo.one (step_scanStore2_ssep hL w s rest (by simpa using hs))
    have hd : Function.update (Function.update (Function.update s src rest) d1 (s d1)) d2
        (s d2) = Function.update s src rest := by
      have hv1 : (Function.update s src rest) d1 = s d1 :=
        Function.update_of_ne (Ne.symm hne1) _ _
      have hv2 : (Function.update (Function.update s src rest) d1 (s d1)) d2 = s d2 := by
        rw [Function.update_of_ne (Ne.symm hne3), Function.update_of_ne (Ne.symm hne2)]
      rw [← hv2, upd_id, ← hv1, upd_id]
    simpa [hd] using h
  | cons x xs ih =>
    intro hxs rest w s hs
    have hx : x ≠ WSym.ssep := hxs x (List.mem_cons_self ..)
    have h1 := step_scanStore2_other hL hne1 hne2 hne3 w s x hx (xs ++ WSym.ssep :: rest)
      (by simpa using hs)
    set s' := Function.update (Function.update (Function.update s src
      (xs ++ WSym.ssep :: rest)) d1 (x :: s d1)) d2 (x :: s d2) with hs'def
    have hsrc' : s' src = xs ++ WSym.ssep :: rest := by
      rw [hs'def, Function.update_of_ne hne2, Function.update_of_ne hne1,
        Function.update_self]
    have hd1' : s' d1 = x :: s d1 := by
      rw [hs'def, Function.update_of_ne hne3, Function.update_self]
    have hd2' : s' d2 = x :: s d2 := by rw [hs'def, Function.update_self]
    obtain ⟨w', h2⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) rest
      { w with sym := some x } s' hsrc'
    rw [hd1', hd2'] at h2
    have heq : Function.update (Function.update (Function.update s' src rest) d1
          (xs.reverse ++ (x :: s d1))) d2 (xs.reverse ++ (x :: s d2))
        = Function.update (Function.update (Function.update s src rest) d1
          ((x :: xs).reverse ++ s d1)) d2 ((x :: xs).reverse ++ s d2) := by
      funext y
      by_cases hy2 : y = d2
      · subst hy2
        simp [List.reverse_cons]
      · by_cases hy1 : y = d1
        · subst hy1
          simp [hy2, List.reverse_cons, hs'def]
        · by_cases hy3 : y = src
          · subst hy3
            simp [hy1, hy2, hs'def]
          · simp [hy1, hy2, hy3, hs'def]
    rw [heq] at h2
    refine ⟨w', ?_⟩
    rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
      simp only [List.length_cons]; omega]
    exact RunsTo.trans (RunsTo.one h1) h2

/-! ## One tail converted and filed -/

theorem encListWith_ne_nil (targets : List (Nat ⊕ Nat)) :
    ∃ (t : Tok) (rest : List Tok), encListWith encState targets = t :: rest := by
  have hne : encNat targets.length ≠ [] := by
    rw [encNat]
    exact fun hc => by simpa using congrArg List.length hc
  rw [encListWith]
  cases h : encNat targets.length with
  | nil => exact absurd h hne
  | cons a as => exact ⟨a, as ++ targets.flatMap encState, by rw [List.cons_append]⟩

/-- **One tail of the frozen store, converted and filed.** The declaration records are
duplicated so the conversion consumes a copy and the frame keeps the original; the tail goes
where the splitter reads it; and the mask the writer produces is filed into the slot — leaving
the frame ready for the next tail. -/
theorem slotStep_run (states tgt : List (Nat ⊕ Nat)) (KQ : Nat)
    (ts : List (List Tok)) (accSyms frame : List WSym) (w : WSt)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ slotStepBound states.length tgt.length (encListWith encState tgt).length
            (stateStore states).length (stateStore tgt).length KQ ∧
      RunsTo wProgram j
        (wcfg .t0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep
            :: (storeSyms (encListWith encState tgt :: ts) ++ WSym.dmark :: frame))
          (WSym.esep :: accSyms) [] [] [] []))
        (wcfg .t0 w' (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame))
          (WSym.esep :: (maskSyms (maskFor states tgt) ++ WSym.sep :: accSyms)) [] []
          [] [])) := by
  -- duplicate the declaration records
  obtain ⟨w1, h1⟩ := scanStore2_run (src := WStk.cand) (d1 := WStk.sbk) (d2 := WStk.kbk)
    (self := WLbl.t0) (cont := WLbl.t1) rfl (by decide) (by decide) (by decide)
    (stateStore states) (storeSyms_no_ssep _)
    (storeSyms (encListWith encState tgt :: ts) ++ WSym.dmark :: frame) w
    (wska [] [] [] [] (stateStore states ++ WSym.ssep
      :: (storeSyms (encListWith encState tgt :: ts) ++ WSym.dmark :: frame))
      (WSym.esep :: accSyms) [] [] [] []) rfl
  simp only [wska_at_sbk, wska_at_kbk, wska_cand, wska_sbk, wska_kbk, List.append_nil] at h1
  -- another tail
  have hsplit : storeSyms (encListWith encState tgt :: ts)
      = tailSyms tgt ++ WSym.sep :: storeSyms ts := by
    rw [storeSyms_cons, recSyms, tailSyms, List.append_assoc, List.singleton_append]
  obtain ⟨t0, rest0, htr⟩ := encListWith_ne_nil tgt
  have hx : tailSyms tgt = WSym.tok t0 :: rest0.map WSym.tok := by
    rw [tailSyms, htr, List.map_cons]
  have hxtok : WSym.tok t0 ≠ WSym.dmark := fun hcc => by simp at hcc
  have h2 := step_t1_other w1
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (storeSyms (encListWith encState tgt :: ts) ++ WSym.dmark :: frame)
      (WSym.esep :: accSyms) [] [] [] []) (WSym.tok t0)
    (rest0.map WSym.tok ++ WSym.sep :: storeSyms ts ++ WSym.dmark :: frame)
    (by
      rw [wska_at_cand, hsplit, hx]
      simp only [List.cons_append, List.append_assoc])
    hxtok
  -- take the tail off the frame
  obtain ⟨w3, h3⟩ := moveRec_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.t2)
    (cont := WLbl.t3) (done := WLbl.e0) rfl (by decide) (encListWith encState tgt)
    (storeSyms ts ++ WSym.dmark :: frame) { w1 with sym := some (WSym.tok t0) }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (storeSyms (encListWith encState tgt :: ts) ++ WSym.dmark :: frame)
      (WSym.esep :: accSyms) [] [] [] [])
    (by
      rw [wska_at_cand, hsplit, tailSyms, List.append_assoc, List.cons_append])
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h3
  have h4 := xfer_run (src := WStk.obk) (dst := WStk.npre) (self := WLbl.t3)
    (cont := WLbl.t4) (upd := fun w => { w with sym := none }) rfl (by decide)
    (recSyms (encListWith encState tgt)).reverse w3
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (storeSyms ts ++ WSym.dmark :: frame) (WSym.esep :: accSyms) []
      (recSyms (encListWith encState tgt)).reverse [] []) rfl
  simp only [wska_at_npre, wska_obk, wska_npre, List.reverse_reverse, List.append_nil] at h4
  -- put the frame's copy of the declarations back, and the working copy on top
  have h5 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.t4) (L' := WLbl.t5) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (storeSyms ts ++ WSym.dmark :: frame) (WSym.esep :: accSyms) [] []
      (recSyms (encListWith encState tgt)) [])
  simp only [wska_at_cand, wska_cand] at h5
  have h6 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.t5)
    (cont := WLbl.t6) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (stateStore states).reverse [] (stateStore states).reverse
      (WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame)) (WSym.esep :: accSyms) [] []
      (recSyms (encListWith encState tgt)) []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse] at h6
  have h7 := step_pushc (k := WStk.cand) (x := WSym.tmark) (L := WLbl.t6) (L' := WLbl.t7) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (stateStore states).reverse [] []
      (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame))
      (WSym.esep :: accSyms) [] [] (recSyms (encListWith encState tgt)) [])
  simp only [wska_at_cand, wska_cand] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.t7) (L' := WLbl.t8) rfl
    { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (stateStore states).reverse [] []
      (WSym.tmark :: (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame)))
      (WSym.esep :: accSyms) [] [] (recSyms (encListWith encState tgt)) [])
  simp only [wska_at_cand, wska_cand] at h8
  have h9 := xfer_run (src := WStk.kbk) (dst := WStk.cand) (self := WLbl.t8)
    (cont := WLbl.s0) (upd := fun _ => ({ sym := none, eq := true, hit := false } : WSt)) rfl
    (by decide) (stateStore states).reverse { sym := none, eq := w3.eq, hit := w3.hit }
    (wska [] (stateStore states).reverse [] []
      (WSym.ssep :: WSym.tmark
        :: (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame)))
      (WSym.esep :: accSyms) [] [] (recSyms (encListWith encState tgt)) []) rfl
  simp only [wska_at_cand, wska_kbk, wska_cand, List.reverse_reverse] at h9
  -- the conversion
  obtain ⟨j10, w10, hj10, h10⟩ := tailMask_cont states tgt KQ WSym.tmark WLbl.t9
    (Or.inl ⟨rfl, rfl⟩)
    (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame)) accSyms
    ({ sym := none, eq := true, hit := false } : WSt) hKQ
  rw [show recSyms (encListWith encState tgt) = tailSyms tgt ++ [WSym.sep] from by
    rw [recSyms, tailSyms]] at h9
  -- drop the splitter's store, and file the mask
  have h11 := drain_run (src := WStk.str) (self := WLbl.t9) (cont := WLbl.t10) rfl
    (stateStore tgt) w10
    (wska [] [] (stateStore tgt) []
      (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame)) accSyms
      (maskSyms (maskFor states tgt) ++ [WSym.sep]) [] [] []) rfl
  simp only [wska_str] at h11
  have h12 := xfer_run (src := WStk.out) (dst := WStk.obk) (self := WLbl.t10)
    (cont := WLbl.t11) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms (maskFor states tgt) ++ [WSym.sep])
    { sym := none, eq := w10.eq, hit := w10.hit }
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame)) accSyms
      (maskSyms (maskFor states tgt) ++ [WSym.sep]) [] [] []) rfl
  simp only [wska_at_obk, wska_out, wska_obk, List.append_nil] at h12
  have h13 := xfer_run (src := WStk.obk) (dst := WStk.cbk) (self := WLbl.t11)
    (cont := WLbl.t12) (upd := fun w => { w with sym := none }) rfl (by decide)
    (maskSyms (maskFor states tgt) ++ [WSym.sep]).reverse
    { sym := none, eq := w10.eq, hit := w10.hit }
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame)) accSyms []
      (maskSyms (maskFor states tgt) ++ [WSym.sep]).reverse [] []) rfl
  simp only [wska_at_cbk, wska_obk, wska_cbk, List.reverse_reverse] at h13
  rw [show (maskSyms (maskFor states tgt) ++ [WSym.sep]) ++ accSyms
      = maskSyms (maskFor states tgt) ++ WSym.sep :: accSyms from by
    rw [List.append_assoc, List.singleton_append]] at h13
  have h14 := step_pushc (k := WStk.cbk) (x := WSym.esep) (L := WLbl.t12) (L' := WLbl.t0) rfl
    { sym := none, eq := w10.eq, hit := w10.hit }
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: (storeSyms ts ++ WSym.dmark :: frame))
      (maskSyms (maskFor states tgt) ++ WSym.sep :: accSyms) [] [] [] [])
  simp only [wska_at_cbk, wska_cbk] at h14
  have c1 := RunsTo.trans h1 (RunsTo.one h2)
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 (RunsTo.one h5)
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 (RunsTo.one h7)
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have c8 := RunsTo.trans c7 h9
  have c9 := RunsTo.trans c8 h10
  have c10 := RunsTo.trans c9 h11
  have c11 := RunsTo.trans c10 h12
  have c12 := RunsTo.trans c11 h13
  have hchain := RunsTo.trans c12 (RunsTo.one h14)
  refine ⟨_, _, ?_, hchain⟩
  have hml : (maskSyms (maskFor states tgt) ++ [WSym.sep]).length = states.length + 1 := by
    rw [List.length_append, maskSyms_eq, List.length_map, maskFor, List.length_map]
    rfl
  have hrl : (recSyms (encListWith encState tgt)).reverse.length
      = (encListWith encState tgt).length + 1 := by
    rw [List.length_reverse, recSyms_length]
  simp only [slotStepBound, List.length_reverse, hml, hrl] at hj10 ⊢
  omega

theorem tailMaskBound_mono {W KQ NT NT' ST ST' : Nat} (hN : NT ≤ NT') (hS : ST ≤ ST') :
    tailMaskBound W NT ST KQ ≤ tailMaskBound W NT' ST' KQ := by
  have h1 : insertBound (ST + KQ + 1) KQ (NT + 1) ≤ insertBound (ST' + KQ + 1) KQ (NT' + 1) :=
    insertBound_mono3 (by omega) (le_refl _) (by omega)
  have h2 : W * bitBound ST KQ NT ≤ W * bitBound ST' KQ NT' := by
    have : bitBound ST KQ NT ≤ bitBound ST' KQ NT' := by
      simp only [bitBound]
      omega
    exact Nat.mul_le_mul (le_refl W) this
  simp only [tailMaskBound, splitBound, maskBound]
  omega

/-! ## The loop, and the slot it leaves

One conversion per matching tail, the masks filed newest-first — so the slot comes out in the
order the tails were given, which is the order `genRecs` reversed. -/

theorem slot_loop (states : List (Nat ⊕ Nat)) (KQ NT ST SS : Nat) (ctl : List WSym)
    (hKQ : ∀ q ∈ states, (encState q).length ≤ KQ)
    (hctl : ∀ x ∈ ctl.head?, x = WSym.smark) :
    ∀ (tgts : List (List (Nat ⊕ Nat))) (accSyms frame : List WSym) (w : WSt),
      (∀ T ∈ tgts, T.length ≤ NT ∧ (encListWith encState T).length ≤ ST
        ∧ (stateStore T).length ≤ SS) → (∀ x ∈ accSyms, x ≠ WSym.smark) →
      ∃ (j : Nat) (w' : WSt),
        j ≤ tgts.length * slotStepBound states.length NT ST (stateStore states).length SS KQ
            + (3 * (stateStore states).length
              + 2 * (accSyms.length + tgts.length * (states.length + 2)) + 8) ∧
        RunsTo wProgram j
          (wcfg .t0 w (wska [] [] [] []
            (stateStore states ++ WSym.ssep
              :: (storeSyms (tgts.map (fun T => encListWith encState T))
                ++ WSym.dmark :: frame)) (WSym.esep :: (accSyms ++ ctl)) [] [] [] []))
          (wcfg .e6 w' (wska [] []
            (storeSyms ((tgts.reverse.map (maskFor states)).map maskToks) ++ accSyms) []
            (stateStore states ++ WSym.ssep :: frame) ctl [] [] [] [])) := by
  intro tgts
  induction tgts with
  | nil =>
    intro accSyms frame w _ hacc
    -- the tails are spent: the slot becomes the store
    obtain ⟨w1, h1⟩ := scanStore2_run (src := WStk.cand) (d1 := WStk.sbk) (d2 := WStk.kbk)
      (self := WLbl.t0) (cont := WLbl.t1) rfl (by decide) (by decide) (by decide)
      (stateStore states) (storeSyms_no_ssep _) (WSym.dmark :: frame) w
      (wska [] [] [] [] (stateStore states ++ WSym.ssep
        :: (storeSyms (([] : List (List (Nat ⊕ Nat))).map (fun T => encListWith encState T))
          ++ WSym.dmark :: frame)) (WSym.esep :: (accSyms ++ ctl)) [] [] [] [])
      (by rw [wska_at_cand]; rfl)
    simp only [wska_at_sbk, wska_at_kbk, wska_cand, wska_sbk, wska_kbk, List.append_nil] at h1
    have h2 := step_t1_dmark w1
      (wska [] (stateStore states).reverse [] (stateStore states).reverse
        (WSym.dmark :: frame) (WSym.esep :: (accSyms ++ ctl)) [] [] [] []) frame
      (wska_at_cand ..)
    rw [wska_cand] at h2
    have h3 := drain_run (src := WStk.kbk) (self := WLbl.e0) (cont := WLbl.e1) rfl
      (stateStore states).reverse { w1 with sym := some WSym.dmark }
      (wska [] (stateStore states).reverse [] (stateStore states).reverse frame
        (WSym.esep :: (accSyms ++ ctl)) [] [] [] []) rfl
    simp only [wska_kbk, List.length_reverse] at h3
    have h4 := step_e1 { sym := none, eq := w1.eq, hit := w1.hit }
      (wska [] [] [] (stateStore states).reverse frame (WSym.esep :: (accSyms ++ ctl))
        [] [] [] [])
      WSym.esep (accSyms ++ ctl) (wska_at_cbk ..)
    rw [wska_cbk] at h4
    -- the slot moves off the accumulator, and anything the driver left below its mark stays
    have h5 := scanUntil_run (m := WSym.smark) (src := WStk.cbk) (dst := WStk.obk)
      (self := WLbl.e2) (cont := WLbl.e3) rfl (by decide) accSyms ctl
      { sym := some WSym.esep, eq := w1.eq, hit := w1.hit }
      (wska [] [] [] (stateStore states).reverse frame (accSyms ++ ctl) [] [] [] []) rfl
      hacc hctl
    simp only [wska_at_obk, wska_cbk, wska_obk, List.append_nil] at h5
    have h6 := xfer_run (src := WStk.obk) (dst := WStk.str) (self := WLbl.e3)
      (cont := WLbl.e4) (upd := fun w => { w with sym := none }) rfl (by decide)
      accSyms.reverse { sym := ctl.head?, eq := w1.eq, hit := w1.hit }
      (wska [] [] [] (stateStore states).reverse frame ctl [] accSyms.reverse [] []) rfl
    simp only [wska_at_str, wska_obk, wska_str, List.reverse_reverse, List.append_nil,
      List.length_reverse] at h6
    have h7 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.e4) (L' := WLbl.e5) rfl
      { sym := none, eq := w1.eq, hit := w1.hit }
      (wska [] [] accSyms (stateStore states).reverse frame ctl [] [] [] [])
    simp only [wska_at_cand, wska_cand] at h7
    have h8 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.e5)
      (cont := WLbl.e6) (upd := fun w => { w with sym := none }) rfl (by decide)
      (stateStore states).reverse { sym := none, eq := w1.eq, hit := w1.hit }
      (wska [] [] accSyms (stateStore states).reverse (WSym.ssep :: frame) ctl [] [] [] [])
      rfl
    simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
      List.length_reverse] at h8
    have c1 := RunsTo.trans h1 (RunsTo.one h2)
    have c2 := RunsTo.trans c1 h3
    have c3 := RunsTo.trans c2 (RunsTo.one h4)
    have c4 := RunsTo.trans c3 h5
    have c5 := RunsTo.trans c4 h6
    have c6 := RunsTo.trans c5 (RunsTo.one h7)
    have hchain := RunsTo.trans c6 h8
    simp only [List.reverse_nil, List.map_nil, storeSyms, List.flatMap_nil, List.nil_append,
      List.length_nil, Nat.zero_mul, Nat.zero_add]
    refine ⟨_, _, ?_, hchain⟩
    omega
  | cons tgt tgts ih =>
    intro accSyms frame w hsz hacc
    have hsz1 := hsz tgt (List.mem_cons_self ..)
    obtain ⟨j1, w1, hj1, h1⟩ := slotStep_run states tgt KQ
      (tgts.map (fun T => encListWith encState T)) (accSyms ++ ctl) frame w hKQ
    obtain ⟨j2, w2, hj2, h2⟩ := ih (maskSyms (maskFor states tgt) ++ WSym.sep :: accSyms)
      frame w1 (fun T hT => hsz T (List.mem_cons_of_mem tgt hT))
      (by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact maskSyms_no_smark _ x hx
        · rcases List.mem_cons.1 hx with hx | hx
          · rw [hx]; exact fun hc => by simp at hc
          · exact hacc x hx)
    rw [show (maskSyms (maskFor states tgt) ++ WSym.sep :: accSyms) ++ ctl
        = maskSyms (maskFor states tgt) ++ WSym.sep :: (accSyms ++ ctl) from by
      rw [List.append_assoc, List.cons_append]] at h2
    refine ⟨j1 + j2, w2, ?_, ?_⟩
    · -- this conversion, charged at the sizes the hypotheses allow
      have hstep : slotStepBound states.length tgt.length (encListWith encState tgt).length
            (stateStore states).length (stateStore tgt).length KQ
          ≤ slotStepBound states.length NT ST (stateStore states).length SS KQ := by
        have ht := tailMaskBound_mono (W := states.length) (KQ := KQ) hsz1.1 hsz1.2.2
        simp only [slotStepBound]
        omega
      have hlacc : (maskSyms (maskFor states tgt) ++ WSym.sep :: accSyms).length
          = accSyms.length + (states.length + 1) := by
        rw [List.length_append, List.length_cons, maskSyms_eq, List.length_map, maskFor,
          List.length_map]
        omega
      rw [hlacc] at hj2
      have hlen : (tgt :: tgts).length
            * slotStepBound states.length NT ST (stateStore states).length SS KQ
          = slotStepBound states.length NT ST (stateStore states).length SS KQ
            + tgts.length * slotStepBound states.length NT ST (stateStore states).length SS
              KQ := by
        rw [List.length_cons, Nat.succ_mul]
        omega
      simp only [List.length_cons, Nat.succ_mul] at hj2 ⊢
      omega
    · have hchain := RunsTo.trans h1 h2
      have hrw : storeSyms ((((tgt :: tgts).reverse).map (maskFor states)).map maskToks)
            ++ accSyms
          = storeSyms ((tgts.reverse.map (maskFor states)).map maskToks)
            ++ (maskSyms (maskFor states tgt) ++ WSym.sep :: accSyms) := by
        rw [List.reverse_cons, List.map_append, List.map_append, storeSyms,
          List.flatMap_append, ← storeSyms, ← storeSyms, List.append_assoc]
        simp only [List.map_cons, List.map_nil, storeSyms, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, recSyms, maskSyms, List.append_assoc,
          List.singleton_append]
      rw [hrw]
      exact hchain

/-! ## The matched tails are `edgesFrom`'s obligation lists -/

/-- The two `BEq` instances a declared state can be compared with agree: the derived one and
the one a `DecidableEq` gives. -/
theorem sum_beq_eq (a b : Nat ⊕ Nat) :
    (@BEq.beq (Nat ⊕ Nat) Sum.instBEq a b)
      = (@BEq.beq (Nat ⊕ Nat) instBEqOfDecidableEq a b) := by
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- **What the generation scan selects, with no new head**: the obligation tail of every edge
out of `q` reading `γ`, in `Obligation.edgesFrom`'s own order. -/
theorem genRecs_tails (A : Automaton (Nat ⊕ Nat) Nat) (q : Nat ⊕ Nat) (γ : Nat) :
    genRecs (edgeHead q γ) [] (A.edges.map encEdge)
      = (Obligation.edgesFrom A q γ).map (fun e => encListWith encState e.targets) := by
  have hfilter : (A.edges.map encEdge).filter (fun r => (edgeHead q γ).isPrefixOf r)
      = (Obligation.edgesFrom A q γ).map encEdge := by
    rw [Obligation.edgesFrom, List.filter_map]
    congr 2
    funext e
    show (edgeHead q γ).isPrefixOf (encEdge e) = _
    rw [edgeHead_prefix, sum_beq_eq]
  rw [genRecs, hfilter, List.map_map]
  refine List.map_congr_left (fun e he => ?_)
  have hmem : e.source = q ∧ e.letter = γ := by
    rw [Obligation.edgesFrom] at he
    have h := List.of_mem_filter he
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h
  show [] ++ (encEdge e).drop (edgeHead q γ).length = _
  have henc : encEdge e = edgeHead q γ ++ encListWith encState e.targets := by
    rw [encEdge, edgeHead, hmem.1, hmem.2, List.append_assoc]
  rw [henc, List.drop_left, List.nil_append]

/-! ## The setup, and one whole slot -/

/-- **The frame, laid down.** The key the scan matched with is dropped, the frozen table and the
matched tails go into the frame on the candidate stack, and the declaration records go back on
top — with an empty slot marked on the writer's own stack. -/
theorem slotSetup_run (states : List (Nat ⊕ Nat)) (k : List Tok) (tbl : List WSym)
    (tails tl ctl : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j = (k.length + 1) + ((stateStore states).length + 1) + (tbl.length + 1)
            + (tbl.length + 1) + 1 + (tails.length + 1) + (tails.length + 1) + 1
            + ((stateStore states).length + 1) + 1 ∧
      RunsTo wProgram j
        (wcfg .u0 w (wska (keySyms k) [] tbl []
          (stateStore states ++ WSym.ssep :: tl) ctl tails [] [] []))
        (wcfg .t0 w' (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (tails ++ WSym.dmark :: (tbl ++ tl)))
          (WSym.esep :: ctl) [] [] [] [])) := by
  have h1 := drain_run (src := WStk.key) (self := WLbl.u0) (cont := WLbl.u1) rfl (keySyms k) w
    (wska (keySyms k) [] tbl [] (stateStore states ++ WSym.ssep :: tl) ctl tails [] [] []) rfl
  simp only [wska_key, keySyms_length] at h1
  obtain ⟨w2, h2⟩ := scanStore_run (src := WStk.cand) (dst := WStk.sbk) (self := WLbl.u1)
    (cont := WLbl.u2) rfl (by decide) (stateStore states) (storeSyms_no_ssep _) tl
    { sym := none, eq := w.eq, hit := w.hit }
    (wska [] [] tbl [] (stateStore states ++ WSym.ssep :: tl) ctl tails [] [] []) rfl
  simp only [wska_at_sbk, wska_cand, wska_sbk, List.append_nil] at h2
  have h3 := xfer_run (src := WStk.str) (dst := WStk.obk) (self := WLbl.u2) (cont := WLbl.u3)
    (upd := fun w => { w with sym := none }) rfl (by decide) tbl w2
    (wska [] [] tbl (stateStore states).reverse tl ctl tails [] [] []) rfl
  simp only [wska_at_obk, wska_str, wska_obk, List.append_nil] at h3
  have h4 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.u3)
    (cont := WLbl.u4) (upd := fun w => { w with sym := none }) rfl (by decide) tbl.reverse
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] (stateStore states).reverse tl ctl tails tbl.reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse, List.length_reverse] at h4
  have h5 := step_pushc (k := WStk.cand) (x := WSym.dmark) (L := WLbl.u4) (L' := WLbl.u5) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] (stateStore states).reverse (tbl ++ tl) ctl tails [] [] [])
  simp only [wska_at_cand, wska_cand] at h5
  have h6 := xfer_run (src := WStk.out) (dst := WStk.obk) (self := WLbl.u5) (cont := WLbl.u6)
    (upd := fun w => { w with sym := none }) rfl (by decide) tails
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] (stateStore states).reverse (WSym.dmark :: (tbl ++ tl)) ctl tails [] [] [])
    rfl
  simp only [wska_at_obk, wska_out, wska_obk, List.append_nil] at h6
  have h7 := xfer_run (src := WStk.obk) (dst := WStk.cand) (self := WLbl.u6)
    (cont := WLbl.u7) (upd := fun w => { w with sym := none }) rfl (by decide) tails.reverse
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] (stateStore states).reverse (WSym.dmark :: (tbl ++ tl)) ctl []
      tails.reverse [] []) rfl
  simp only [wska_at_cand, wska_obk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h7
  have h8 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.u7) (L' := WLbl.u8) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] (stateStore states).reverse (tails ++ WSym.dmark :: (tbl ++ tl)) ctl []
      [] [] [])
  simp only [wska_at_cand, wska_cand] at h8
  have h9 := xfer_run (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.u8)
    (cont := WLbl.u9) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: (tails ++ WSym.dmark :: (tbl ++ tl))) ctl [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse,
    List.length_reverse] at h9
  have h10 := step_pushc (k := WStk.cbk) (x := WSym.esep) (L := WLbl.u9) (L' := WLbl.t0) rfl
    { sym := none, eq := w2.eq, hit := w2.hit }
    (wska [] [] [] [] (stateStore states ++ WSym.ssep :: (tails ++ WSym.dmark :: (tbl ++ tl)))
      ctl [] [] [] [])
  simp only [wska_at_cbk, wska_cbk] at h10
  have c1 := RunsTo.trans h1 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 (RunsTo.one h5)
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 (RunsTo.one h8)
  have c8 := RunsTo.trans c7 h9
  have hchain := RunsTo.trans c8 (RunsTo.one h10)
  exact ⟨_, _, rfl, hchain⟩

/-- **One declaration's slot of edge masks, as one machine run over the frozen store.** The
generation scan matches the complete head `edgeHead q γ` — which is `Obligation.edgesFrom` — and
the slot builder converts each matching record's obligation tail, filing the masks into one
serialized slot: exactly `storeSyms ((edgeMasks states A q γ).map maskToks)`, the symbols a
layer entry run reads. The frozen store and the declaration records are preserved, framed on the
candidate stack. -/
theorem slot_cont (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q : Nat ⊕ Nat) (γ : Nat) (W KQ NT ST SS : Nat) (tl ctl : List WSym)
    (hctl : ∀ x ∈ ctl.head?, x = WSym.smark)
    (hK : (edgeHead q γ).length ≤ W)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ W)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hsz : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
      ∧ (encListWith encState e.targets).length ≤ ST ∧ (stateStore e.targets).length ≤ SS) :
    ∃ (j : Nat) (w' : WSt),
      j + 1 ≤ slotBound states.length NT ST (stateStore states).length SS KQ W
            (A.edges.map encEdge).length (edgeStore A.edges).length
            (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length
            (Obligation.edgesFrom A q γ).length (edgeHead q γ).length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart (wska (keySyms (edgeHead q γ)) [] (edgeStore A.edges) []
          (WSym.gmark :: (stateStore states ++ WSym.ssep :: tl)) ctl [] [] [] []))
        (wcfg .e6 w' (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ tl)) ctl [] [] [] [])) := by
  obtain ⟨j1, w1, hj1, h1⟩ := gen_run W (edgeHead q γ) [] (A.edges.map encEdge)
    (WSym.gmark :: (stateStore states ++ WSym.ssep :: tl)) ctl hK (by simp) hW
  rw [show keySyms ([] : List Tok) = [] from rfl, List.reverse_nil, ← edgeStore] at h1
  have h2 := step_gmv_mark w1
    (wska (keySyms (edgeHead q γ)) [] (edgeStore A.edges) []
      (WSym.gmark :: (stateStore states ++ WSym.ssep :: tl)) ctl
      (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse) [] [] [])
    (stateStore states ++ WSym.ssep :: tl) (wska_at_cand ..)
  rw [wska_cand] at h2
  obtain ⟨j3, w3, hj3, h3⟩ := slotSetup_run states (edgeHead q γ) (edgeStore A.edges)
    (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse) tl ctl
    { w1 with sym := some WSym.gmark }
  have htails : (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse
      = (((Obligation.edgesFrom A q γ).map Edge.targets).reverse).map
        (fun T => encListWith encState T) := by
    rw [genRecs_tails, ← List.map_reverse, ← List.map_reverse, List.map_map]
    simp only [Function.comp_def]
  obtain ⟨j4, w4, hj4, h4⟩ := slot_loop states KQ NT ST SS ctl hKQ hctl
    (((Obligation.edgesFrom A q γ).map Edge.targets).reverse) []
    (edgeStore A.edges ++ tl) w3
    (by
      intro T hT
      obtain ⟨e, he, hTe⟩ := List.mem_map.1 (List.mem_reverse.1 hT)
      rw [← hTe]
      exact hsz e he)
    (by simp)
  simp only [List.append_nil, List.nil_append] at h4
  rw [← htails] at h4
  have hmasks : ((((Obligation.edgesFrom A q γ).map Edge.targets).reverse).reverse.map
        (maskFor states)).map maskToks
      = (edgeMasks states A q γ).map maskToks := by
    rw [List.reverse_reverse, edgeMasks]
    simp only [List.map_map, Function.comp_def]
  rw [hmasks] at h4
  have c1 := RunsTo.trans h1 (RunsTo.one h2)
  have c2 := RunsTo.trans c1 h3
  have hchain := RunsTo.trans c2 h4
  refine ⟨_, _, ?_, hchain⟩
  have hlenT : (((Obligation.edgesFrom A q γ).map Edge.targets).reverse).length
      = (Obligation.edgesFrom A q γ).length := by
    rw [List.length_reverse, List.length_map]
  rw [hlenT] at hj4
  simp only [slotBound, List.length_nil] at hj1 hj3 hj4 ⊢
  omega

/-- **One declaration's slot, standalone**: with nothing below the accumulator the exit halts,
which is the one-slot statement the layer entry reads. -/
theorem slot_machine (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (q : Nat ⊕ Nat) (γ : Nat) (W KQ NT ST SS : Nat) (tl : List WSym)
    (hK : (edgeHead q γ).length ≤ W)
    (hW : ∀ r ∈ A.edges.map encEdge, r.length ≤ W)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hsz : ∀ e ∈ Obligation.edgesFrom A q γ, e.targets.length ≤ NT
      ∧ (encListWith encState e.targets).length ≤ ST ∧ (stateStore e.targets).length ≤ SS) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ slotBound states.length NT ST (stateStore states).length SS KQ W
            (A.edges.map encEdge).length (edgeStore A.edges).length
            (storeSyms (genRecs (edgeHead q γ) [] (A.edges.map encEdge)).reverse).length
            (Obligation.edgesFrom A q γ).length (edgeHead q γ).length ∧
      RunsTo wProgram j
        (wcfg .gcmp wStart (wska (keySyms (edgeHead q γ)) [] (edgeStore A.edges) []
          (WSym.gmark :: (stateStore states ++ WSym.ssep :: tl)) [] [] [] [] []))
        (whlt w' (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ tl)) [] [] [] [] [])) := by
  obtain ⟨j, w', hj, h⟩ := slot_cont states A q γ W KQ NT ST SS tl [] (by simp) hK hW hKQ hsz
  have hlast := step_e6_nil w'
    (wska [] [] (storeSyms ((edgeMasks states A q γ).map maskToks)) []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ tl)) [] [] [] [] []) rfl
  refine ⟨j + 1, _, ?_, RunsTo.trans h (RunsTo.one hlast)⟩
  simp only [slotBound] at hj ⊢
  omega

end Silmaril.Proofs.Computability.Pds.Store
