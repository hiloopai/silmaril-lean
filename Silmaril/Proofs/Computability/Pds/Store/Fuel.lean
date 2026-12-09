module

public import Silmaril.Proofs.Computability.Pds.Store.Iter

/-!
# The fuel, computed on the machine

The saturation loop of `satIter_machine` reads a unary count off its own frame. This module
**computes** that count, on the same `FinTM2`, from the canonical data the instance already
carries: the declaration records and the encoded letter records. Nothing exponential is supplied —
the machine doubles.

The arithmetic is three counted loops:

| Loop | What it does | Cost |
| --- | --- | --- |
| `.fg5`–`.fg7` | one doubling a declaration: `2 ^ W` | linear in its own output |
| `.fg8`–`.fg10` | one copy of `2 ^ W` a letter: `L · 2 ^ W` | one pass a unit of `L` |
| `.fg14`–`.fg16` | one copy of that a declaration: `W · (L · 2 ^ W)` | one pass a unit of `W` |

`W` is the number of declaration records and `L` the number of letter records, both **read off
the records themselves** by the `tally` pass. The product is
`Saturation.satClosed_saturate_of_le`'s own round bound, so the loop that follows needs no
stability test.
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

/-! ## The counter's own step -/

theorem step_tick_nil {src : WStk} {self body done : WLbl}
    (hL : wProgram self = tick src body done) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg self w s) = some (wcfg done { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  simp only [tick, TM2.stepAux, h, List.head?_nil, List.tail_nil, Option.isNone_none,
    Bool.cond_true]
  rw [upd_self h]
  rfl

theorem step_tick_cons {src : WStk} {self body done : WLbl}
    (hL : wProgram self = tick src body done) (w : WSt) (s : WStk → List WSym) (x : WSym)
    (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg self w s)
      = some (wcfg body { w with sym := some x } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  simp only [tick, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false]
  rfl

/-! ## The doubling pass -/

theorem step_dbl_nil {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = dbl src dst self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg self w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  simp only [dbl, TM2.stepAux, h, List.head?_nil, List.tail_nil, Option.isNone_none,
    Bool.cond_true]
  rw [upd_self h]
  rfl

theorem step_dbl_cons {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = dbl src dst self cont) (hne : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (x : WSym) (xs : List WSym) (h : s src = x :: xs) :
    TM2.step wProgram (wcfg self w s)
      = some (wcfg self { w with sym := some x }
          (Function.update (Function.update s src xs) dst (x :: x :: s dst))) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  simp only [dbl, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, Option.getD_some, Function.update_self, Function.update_idem,
    Function.update_of_ne (Ne.symm hne)]
  rfl

/-- Two more of the same symbol at the far end of a block of them. -/
theorem replicate_append_two (n : Nat) (x : WSym) (t : List WSym) :
    List.replicate (2 * n) x ++ x :: x :: t = List.replicate (2 * (n + 1)) x ++ t := by
  have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [h1, List.replicate_add, List.append_assoc]
  rfl

/-- **The doubling pass, run**: a unary number read off one stack and written twice onto
another. -/
theorem dbl_run {src dst : WStk} {self cont : WLbl}
    (hL : wProgram self = dbl src dst self cont) (hne : src ≠ dst) (x : WSym) :
    ∀ (n : Nat) (w : WSt) (s : WStk → List WSym), s src = List.replicate n x →
      ∃ (w' : WSt), RunsTo wProgram (n + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update s src []) dst
          (List.replicate (2 * n) x ++ s dst))) := by
  intro n
  induction n with
  | zero =>
    intro w s hs
    refine ⟨{ w with sym := none }, ?_⟩
    have h := RunsTo.one (step_dbl_nil hL w s (by simpa using hs))
    have hs0 : s src = [] := by simpa using hs
    have hd : Function.update (Function.update s src []) dst (s dst) = s := by
      have hv : (Function.update s src []) dst = s dst := Function.update_of_ne (Ne.symm hne) _ _
      rw [← hv, upd_id, upd_self hs0]
    simpa only [Nat.zero_add, Nat.mul_zero, List.replicate_zero, List.nil_append, hd] using h
  | succ n ih =>
    intro w s hs
    have hcons : s src = x :: List.replicate n x := by
      rw [hs, List.replicate_succ]
    have h1 := step_dbl_cons hL hne w s x (List.replicate n x) hcons
    set s' := Function.update (Function.update s src (List.replicate n x)) dst
      (x :: x :: s dst) with hs'def
    have hsrc' : s' src = List.replicate n x := by
      rw [hs'def, Function.update_of_ne hne, Function.update_self]
    have hdst' : s' dst = x :: x :: s dst := by rw [hs'def, Function.update_self]
    obtain ⟨w', h2⟩ := ih { w with sym := some x } s' hsrc'
    rw [hdst'] at h2
    have heq : Function.update (Function.update s' src []) dst
          (List.replicate (2 * n) x ++ x :: x :: s dst)
        = Function.update (Function.update s src []) dst
          (List.replicate (2 * (n + 1)) x ++ s dst) := by
      funext y
      by_cases hy : y = dst
      · subst hy
        simp only [Function.update_self]
        exact replicate_append_two n x (s y)
      · by_cases hy2 : y = src
        · subst hy2
          simp [hy, hs'def]
        · simp [hy, hy2, hs'def]
    rw [heq] at h2
    refine ⟨w', ?_⟩
    rw [show n + 1 + 1 = 1 + (n + 1) from by omega]
    exact RunsTo.trans (RunsTo.one h1) h2

/-! ## The tally pass -/

theorem step_tally_nil {src dst cnt : WStk} {self cont : WLbl}
    (hL : wProgram self = tally src dst cnt self cont) (w : WSt) (s : WStk → List WSym)
    (h : s src = []) :
    TM2.step wProgram (wcfg self w s) = some (wcfg cont { w with sym := none } s) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  simp only [tally, TM2.stepAux, h, List.head?_nil, List.tail_nil, Option.isNone_none,
    Bool.cond_true]
  rw [upd_self h]
  rfl

theorem step_tally_ssep {src dst cnt : WStk} {self cont : WLbl}
    (hL : wProgram self = tally src dst cnt self cont) (w : WSt) (s : WStk → List WSym)
    (xs : List WSym) (h : s src = WSym.ssep :: xs) :
    TM2.step wProgram (wcfg self w s)
      = some (wcfg cont { w with sym := some WSym.ssep } (Function.update s src xs)) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  simp only [tally, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, beq_self_eq_true, Bool.cond_true]
  rfl

theorem step_tally_sep {src dst cnt : WStk} {self cont : WLbl}
    (hL : wProgram self = tally src dst cnt self cont) (h1 : src ≠ dst) (h2 : src ≠ cnt)
    (h3 : dst ≠ cnt) (w : WSt) (s : WStk → List WSym) (xs : List WSym)
    (h : s src = WSym.sep :: xs) :
    TM2.step wProgram (wcfg self w s)
      = some (wcfg self { w with sym := some WSym.sep }
          (Function.update (Function.update (Function.update s src xs) dst (WSym.sep :: s dst))
            cnt (WSym.tok Tok.u :: s cnt))) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  have hb : ((some WSym.sep == some WSym.ssep) = false) := by decide
  simp only [tally, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, Option.getD_some, beq_self_eq_true, Bool.cond_true,
    Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
    Function.update_of_ne (Ne.symm h3)]
  rfl

theorem step_tally_other {src dst cnt : WStk} {self cont : WLbl}
    (hL : wProgram self = tally src dst cnt self cont) (h1 : src ≠ dst) (w : WSt)
    (s : WStk → List WSym) (x : WSym) (xs : List WSym) (h : s src = x :: xs)
    (hx : x ≠ WSym.ssep) (hx2 : x ≠ WSym.sep) :
    TM2.step wProgram (wcfg self w s)
      = some (wcfg self { w with sym := some x }
          (Function.update (Function.update s src xs) dst (x :: s dst))) := by
  show some (TM2.stepAux (wProgram self) w s) = _
  rw [hL]
  have hb : ((some x == some WSym.ssep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  have hb2 : ((some x == some WSym.sep) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx2
  simp only [tally, TM2.stepAux, h, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.cond_false, hb, hb2, Option.getD_some, Function.update_of_ne (Ne.symm h1)]
  rfl

/-- **The tally pass, run**: a framed store moved aside and its records counted — one `u` per
record separator, which is the number the machine needs and does not have. -/
theorem tally_run {src dst cnt : WStk} {self cont : WLbl}
    (hL : wProgram self = tally src dst cnt self cont) (h1 : src ≠ dst) (h2 : src ≠ cnt)
    (h3 : dst ≠ cnt) {tl after : List WSym} (hm : StopMark tl after) :
    ∀ (xs : List WSym), (∀ x ∈ xs, x ≠ WSym.ssep) → ∀ (w : WSt) (s : WStk → List WSym),
      s src = xs ++ tl →
      ∃ (w' : WSt), RunsTo wProgram (xs.length + 1) (wcfg self w s)
        (wcfg cont w' (Function.update (Function.update (Function.update s src after)
          dst (xs.reverse ++ s dst)) cnt
          (List.replicate (xs.count WSym.sep) (WSym.tok Tok.u) ++ s cnt))) := by
  intro xs
  induction xs with
  | nil =>
    intro _ w s hs
    rw [List.nil_append] at hs
    have hd : ∀ (rest : List WSym),
        Function.update (Function.update (Function.update s src rest) dst (s dst)) cnt
          (s cnt) = Function.update s src rest := by
      intro rest
      have hv1 : (Function.update s src rest) dst = s dst :=
        Function.update_of_ne (Ne.symm h1) _ _
      have hv2 : (Function.update (Function.update s src rest) dst (s dst)) cnt = s cnt := by
        rw [Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h2)]
      rw [← hv2, upd_id, ← hv1, upd_id]
    rcases hm with _ | _
    · refine ⟨{ w with sym := none }, ?_⟩
      have h := RunsTo.one (step_tally_nil hL w s hs)
      have hall : Function.update (Function.update (Function.update s src ([] : List WSym)) dst
            (s dst)) cnt (s cnt) = s := by
        rw [hd [], upd_self hs]
      simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append,
        List.count_nil, List.replicate_zero]
      rw [hall]
      exact h
    · refine ⟨{ w with sym := some WSym.ssep }, ?_⟩
      have h := RunsTo.one (step_tally_ssep hL w s _ hs)
      simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append,
        List.count_nil, List.replicate_zero]
      rw [hd after]
      exact h
  | cons x xs ih =>
    intro hxs w s hs
    have hx : x ≠ WSym.ssep := hxs x (List.mem_cons_self ..)
    have hcons : s src = x :: (xs ++ tl) := by rw [hs, List.cons_append]
    by_cases hsep : x = WSym.sep
    · subst hsep
      have h1' := step_tally_sep hL h1 h2 h3 w s (xs ++ tl) hcons
      set s' := Function.update (Function.update (Function.update s src (xs ++ tl)) dst
        (WSym.sep :: s dst)) cnt (WSym.tok Tok.u :: s cnt) with hs'def
      have hsrc' : s' src = xs ++ tl := by
        rw [hs'def, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_self]
      have hdst' : s' dst = WSym.sep :: s dst := by
        rw [hs'def, Function.update_of_ne h3, Function.update_self]
      have hcnt' : s' cnt = WSym.tok Tok.u :: s cnt := by rw [hs'def, Function.update_self]
      obtain ⟨w', h2'⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        { w with sym := some WSym.sep } s' hsrc'
      rw [hdst', hcnt'] at h2'
      have heq : Function.update (Function.update (Function.update s' src after) dst
            (xs.reverse ++ WSym.sep :: s dst)) cnt
            (List.replicate (xs.count WSym.sep) (WSym.tok Tok.u) ++ WSym.tok Tok.u :: s cnt)
          = Function.update (Function.update (Function.update s src after) dst
            ((WSym.sep :: xs).reverse ++ s dst)) cnt
            (List.replicate ((WSym.sep :: xs).count WSym.sep) (WSym.tok Tok.u) ++ s cnt) := by
        funext y
        have hc : (WSym.sep :: xs).count WSym.sep = xs.count WSym.sep + 1 := by
          rw [List.count_cons]; simp
        by_cases hy : y = cnt
        · subst hy
          simp only [Function.update_self, hc, List.replicate_succ']
          simp
        · by_cases hy2 : y = dst
          · subst hy2
            simp [hy, List.reverse_cons, hs'def]
          · by_cases hy3 : y = src
            · subst hy3
              simp [hy, hy2, hs'def]
            · simp [hy, hy2, hy3, hs'def]
      rw [heq] at h2'
      refine ⟨w', ?_⟩
      rw [show (WSym.sep :: xs).length + 1 = 1 + (xs.length + 1) from by
        simp only [List.length_cons]; omega]
      exact RunsTo.trans (RunsTo.one h1') h2'
    · have h1' := step_tally_other hL h1 w s x (xs ++ tl) hcons hx hsep
      set s' := Function.update (Function.update s src (xs ++ tl)) dst (x :: s dst) with hs'def
      have hsrc' : s' src = xs ++ tl := by
        rw [hs'def, Function.update_of_ne h1, Function.update_self]
      have hdst' : s' dst = x :: s dst := by rw [hs'def, Function.update_self]
      have hcnt' : s' cnt = s cnt := by
        rw [hs'def, Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h2)]
      obtain ⟨w', h2'⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        { w with sym := some x } s' hsrc'
      rw [hdst', hcnt'] at h2'
      have heq : Function.update (Function.update (Function.update s' src after) dst
            (xs.reverse ++ x :: s dst)) cnt
            (List.replicate (xs.count WSym.sep) (WSym.tok Tok.u) ++ s cnt)
          = Function.update (Function.update (Function.update s src after) dst
            ((x :: xs).reverse ++ s dst)) cnt
            (List.replicate ((x :: xs).count WSym.sep) (WSym.tok Tok.u) ++ s cnt) := by
        funext y
        have hc : (x :: xs).count WSym.sep = xs.count WSym.sep := by
          rw [List.count_cons]; simp [hsep]
        by_cases hy : y = cnt
        · subst hy
          simp only [Function.update_self, hc]
        · by_cases hy2 : y = dst
          · subst hy2
            simp [hy, List.reverse_cons, hs'def]
          · by_cases hy3 : y = src
            · subst hy3
              simp [hy, hy2, hs'def]
            · simp [hy, hy2, hy3, hs'def]
      rw [heq] at h2'
      refine ⟨w', ?_⟩
      rw [show (x :: xs).length + 1 = 1 + (xs.length + 1) from by
        simp only [List.length_cons]; omega]
      exact RunsTo.trans (RunsTo.one h1') h2'

/-! ## The doubling loop

One pass a declaration, each pass linear in the value it doubles. The invariant is stated with the
initial value as a parameter, which is what makes the bound close: the loop's whole cost is three
times the growth it produces, plus three a turn. -/

theorem doubleLoop_run : ∀ (W n : Nat) (kb sb ca cb ou ob pb : List WSym) (w : WSt),
    ∃ (j : Nat) (w' : WSt),
      j + 3 * n ≤ 3 * (n * 2 ^ W) + 3 * W + 1 ∧
      RunsTo wProgram j
        (wcfg .fg5 w (wska (List.replicate W (WSym.tok Tok.u)) kb
          (List.replicate n (WSym.tok Tok.u)) sb ca cb ou ob [] pb))
        (wcfg .fg8 w' (wska [] kb (List.replicate (n * 2 ^ W) (WSym.tok Tok.u)) sb ca cb ou ob
          [] pb)) := by
  intro W
  induction W with
  | zero =>
    intro n kb sb ca cb ou ob pb w
    refine ⟨1, { w with sym := none }, by omega, ?_⟩
    have h := step_tick_nil (src := WStk.key) (self := WLbl.fg5) (body := WLbl.fg6)
      (done := WLbl.fg8) rfl w
      (wska (List.replicate 0 (WSym.tok Tok.u)) kb (List.replicate n (WSym.tok Tok.u)) sb ca cb
        ou ob [] pb) (by simp [wska])
    simpa only [Nat.pow_zero, Nat.mul_one, List.replicate_zero] using RunsTo.one h
  | succ W ih =>
    intro n kb sb ca cb ou ob pb w
    have h0 := step_tick_cons (src := WStk.key) (self := WLbl.fg5) (body := WLbl.fg6)
      (done := WLbl.fg8) rfl w
      (wska (List.replicate (W + 1) (WSym.tok Tok.u)) kb (List.replicate n (WSym.tok Tok.u)) sb
        ca cb ou ob [] pb) (WSym.tok Tok.u) (List.replicate W (WSym.tok Tok.u))
      (by rw [wska_at_key, List.replicate_succ])
    simp only [wska_key] at h0
    obtain ⟨w1, h1⟩ := dbl_run (src := WStk.str) (dst := WStk.npre) (self := WLbl.fg6)
      (cont := WLbl.fg7) rfl (by decide) (WSym.tok Tok.u) n
      { w with sym := some (WSym.tok Tok.u) }
      (wska (List.replicate W (WSym.tok Tok.u)) kb (List.replicate n (WSym.tok Tok.u)) sb ca cb
        ou ob [] pb) (by rw [wska_at_str])
    simp only [wska_at_npre, wska_str, wska_npre, List.append_nil] at h1
    obtain ⟨w2, h2⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.str) (self := WLbl.fg7)
      (cont := WLbl.fg5) (upd := fun w => { w with sym := none }) rfl (by decide)
      (List.replicate (2 * n) (WSym.tok Tok.u)) w1
      (wska (List.replicate W (WSym.tok Tok.u)) kb [] sb ca cb ou ob
        (List.replicate (2 * n) (WSym.tok Tok.u)) pb) rfl
    simp only [wska_at_str, wska_npre, wska_str, List.reverse_replicate, List.append_nil,
      List.length_replicate] at h2
    obtain ⟨j3, w3, hj3, h3⟩ := ih (2 * n) kb sb ca cb ou ob pb w2
    have hpow : n * 2 ^ (W + 1) = 2 * n * 2 ^ W := by
      rw [Nat.pow_succ]
      rw [Nat.mul_comm 2 n, Nat.mul_assoc, Nat.mul_comm (2 ^ W) 2, ← Nat.mul_assoc]
    rw [hpow]
    refine ⟨1 + ((n + 1) + ((2 * n + 1) + j3)), w3, by omega, ?_⟩
    exact RunsTo.trans (RunsTo.one h0) (RunsTo.trans h1 (RunsTo.trans h2 h3))

/-! ## The multiplications

One copy of the multiplicand per unit of the multiplier, the multiplicand restored each time.
Both loops have the same shape; they differ only in which stacks hold the counter, the
multiplicand and the product. -/

theorem mul1_run : ∀ (L M a : Nat) (ky sb ca cb ob pb : List WSym) (w : WSt),
    ∃ (j : Nat) (w' : WSt),
      j ≤ L * (2 * M + 3) + 1 ∧
      RunsTo wProgram j
        (wcfg .fg8 w (wska ky (List.replicate a (WSym.tok Tok.u))
          (List.replicate M (WSym.tok Tok.u)) sb ca cb
          (List.replicate L (WSym.tok Tok.u)) ob [] pb))
        (wcfg .fg11 w' (wska ky (List.replicate (a + L * M) (WSym.tok Tok.u))
          (List.replicate M (WSym.tok Tok.u)) sb ca cb [] ob [] pb)) := by
  intro L
  induction L with
  | zero =>
    intro M a ky sb ca cb ob pb w
    refine ⟨1, { w with sym := none }, by omega, ?_⟩
    have h := step_tick_nil (src := WStk.out) (self := WLbl.fg8) (body := WLbl.fg9)
      (done := WLbl.fg11) rfl w
      (wska ky (List.replicate a (WSym.tok Tok.u)) (List.replicate M (WSym.tok Tok.u)) sb ca cb
        (List.replicate 0 (WSym.tok Tok.u)) ob [] pb) (by simp [wska])
    simpa only [Nat.zero_mul, Nat.add_zero, List.replicate_zero] using RunsTo.one h
  | succ L ih =>
    intro M a ky sb ca cb ob pb w
    have h0 := step_tick_cons (src := WStk.out) (self := WLbl.fg8) (body := WLbl.fg9)
      (done := WLbl.fg11) rfl w
      (wska ky (List.replicate a (WSym.tok Tok.u)) (List.replicate M (WSym.tok Tok.u)) sb ca cb
        (List.replicate (L + 1) (WSym.tok Tok.u)) ob [] pb) (WSym.tok Tok.u)
      (List.replicate L (WSym.tok Tok.u)) (by rw [wska_at_out, List.replicate_succ])
    simp only [wska_out] at h0
    have h1 := xfer2_run (src := WStk.str) (d1 := WStk.npre) (d2 := WStk.kbk)
      (self := WLbl.fg9) (cont := WLbl.fg10) (upd := fun w => { w with sym := none }) rfl
      (by decide) (by decide) (by decide) (List.replicate M (WSym.tok Tok.u))
      { w with sym := some (WSym.tok Tok.u) }
      (wska ky (List.replicate a (WSym.tok Tok.u)) (List.replicate M (WSym.tok Tok.u)) sb ca cb
        (List.replicate L (WSym.tok Tok.u)) ob [] pb) rfl
    simp only [wska_at_npre, wska_at_kbk, wska_str, wska_npre, wska_kbk, List.reverse_replicate,
      List.append_nil, ← List.replicate_add, List.length_replicate] at h1
    obtain ⟨w2, h2⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.str) (self := WLbl.fg10)
      (cont := WLbl.fg8) (upd := fun w => { w with sym := none }) rfl (by decide)
      (List.replicate M (WSym.tok Tok.u)) { sym := none, eq := w.eq, hit := w.hit }
      (wska ky (List.replicate (M + a) (WSym.tok Tok.u)) [] sb ca cb
        (List.replicate L (WSym.tok Tok.u)) ob (List.replicate M (WSym.tok Tok.u)) pb) rfl
    simp only [wska_at_str, wska_npre, wska_str, List.reverse_replicate, List.append_nil,
      List.length_replicate] at h2
    obtain ⟨j3, w3, hj3, h3⟩ := ih M (M + a) ky sb ca cb ob pb w2
    have harith : M + a + L * M = a + (L + 1) * M := by
      rw [Nat.succ_mul]
      omega
    rw [harith] at h3
    refine ⟨1 + ((M + 1) + ((M + 1) + j3)), w3, ?_, ?_⟩
    · have hL : (L + 1) * (2 * M + 3) = L * (2 * M + 3) + (2 * M + 3) := Nat.succ_mul ..
      omega
    · exact RunsTo.trans (RunsTo.one h0) (RunsTo.trans h1 (RunsTo.trans h2 h3))

theorem mul2_run : ∀ (W M a : Nat) (sb ca cb ou ob pb : List WSym) (w : WSt),
    ∃ (j : Nat) (w' : WSt),
      j ≤ W * (2 * M + 3) + 1 ∧
      RunsTo wProgram j
        (wcfg .fg14 w (wska (List.replicate W (WSym.tok Tok.u))
          (List.replicate M (WSym.tok Tok.u)) (List.replicate a (WSym.tok Tok.u)) sb ca cb ou ob
          [] pb))
        (wcfg .fg17 w' (wska [] (List.replicate M (WSym.tok Tok.u))
          (List.replicate (a + W * M) (WSym.tok Tok.u)) sb ca cb ou ob [] pb)) := by
  intro W
  induction W with
  | zero =>
    intro M a sb ca cb ou ob pb w
    refine ⟨1, { w with sym := none }, by omega, ?_⟩
    have h := step_tick_nil (src := WStk.key) (self := WLbl.fg14) (body := WLbl.fg15)
      (done := WLbl.fg17) rfl w
      (wska (List.replicate 0 (WSym.tok Tok.u)) (List.replicate M (WSym.tok Tok.u))
        (List.replicate a (WSym.tok Tok.u)) sb ca cb ou ob [] pb) (by simp [wska])
    simpa only [Nat.zero_mul, Nat.add_zero, List.replicate_zero] using RunsTo.one h
  | succ W ih =>
    intro M a sb ca cb ou ob pb w
    have h0 := step_tick_cons (src := WStk.key) (self := WLbl.fg14) (body := WLbl.fg15)
      (done := WLbl.fg17) rfl w
      (wska (List.replicate (W + 1) (WSym.tok Tok.u)) (List.replicate M (WSym.tok Tok.u))
        (List.replicate a (WSym.tok Tok.u)) sb ca cb ou ob [] pb) (WSym.tok Tok.u)
      (List.replicate W (WSym.tok Tok.u)) (by rw [wska_at_key, List.replicate_succ])
    simp only [wska_key] at h0
    have h1 := xfer2_run (src := WStk.kbk) (d1 := WStk.npre) (d2 := WStk.str)
      (self := WLbl.fg15) (cont := WLbl.fg16) (upd := fun w => { w with sym := none }) rfl
      (by decide) (by decide) (by decide) (List.replicate M (WSym.tok Tok.u))
      { w with sym := some (WSym.tok Tok.u) }
      (wska (List.replicate W (WSym.tok Tok.u)) (List.replicate M (WSym.tok Tok.u))
        (List.replicate a (WSym.tok Tok.u)) sb ca cb ou ob [] pb) rfl
    simp only [wska_at_npre, wska_at_str, wska_kbk, wska_npre, wska_str, List.reverse_replicate,
      List.append_nil, ← List.replicate_add, List.length_replicate] at h1
    obtain ⟨w2, h2⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.kbk) (self := WLbl.fg16)
      (cont := WLbl.fg14) (upd := fun w => { w with sym := none }) rfl (by decide)
      (List.replicate M (WSym.tok Tok.u)) { sym := none, eq := w.eq, hit := w.hit }
      (wska (List.replicate W (WSym.tok Tok.u)) [] (List.replicate (M + a) (WSym.tok Tok.u)) sb
        ca cb ou ob (List.replicate M (WSym.tok Tok.u)) pb) rfl
    simp only [wska_at_kbk, wska_npre, wska_kbk, List.reverse_replicate, List.append_nil,
      List.length_replicate] at h2
    obtain ⟨j3, w3, hj3, h3⟩ := ih M (M + a) sb ca cb ou ob pb w2
    have harith : M + a + W * M = a + (W + 1) * M := by
      rw [Nat.succ_mul]
      omega
    rw [harith] at h3
    refine ⟨1 + ((M + 1) + ((M + 1) + j3)), w3, ?_, ?_⟩
    · have hW : (W + 1) * (2 * M + 3) = W * (2 * M + 3) + (2 * M + 3) := Nat.succ_mul ..
      omega
    · exact RunsTo.trans (RunsTo.one h0) (RunsTo.trans h1 (RunsTo.trans h2 h3))

/-! ## The whole generator

From the prepared canonical query regions — the declaration records, the edge snapshot, the
system's counted rule list, the **letter records** and a trailer, with no fuel anywhere — to the
saturation loop's own entry, with the count
`|states| · (|letters| · 2 ^ |states|)` written where that loop reads it.

Both factors are read off the records themselves by the `tally` pass; the exponential is produced
by the doubling loop. Nothing exponential is supplied, and the letters are handed back below
everything the rounds touch. -/

/-- The letter records count the letters. -/
theorem letterStore_count_sep (letters : List Nat) :
    (letterStore letters).count WSym.sep = letters.length := by
  rw [letterStore, storeSyms_count_sep, List.length_map]

/-! ### The query's mark, carried above the letter records

The generator reaches the trailer when it has counted the letters, and lays the letters back when
it builds the iteration's frame. A **query's mark** at the head of that trailer is taken off there
and written back **above** the letters, next to the count's own terminator — which is where the
iteration's stop can see it in one transition. Both dispatches are nested in statements the
generator already executes, so neither costs a transition and the mark-free run is unchanged. -/

theorem step_fg18_nil {w : WSt} {key kbk str sbk cbk out obk npre pbk : List WSym} :
    TM2.step wProgram (wcfg .fg18 w (wska key kbk str sbk [] cbk out obk npre pbk))
      = some (wcfg .fg19 { w with sym := none }
          (wska key kbk str sbk [WSym.ssep] cbk out obk npre pbk)) := by
  show some (TM2.stepAux (wProgram .fg18) w _) = _
  simp only [wProgram, TM2.stepAux, wska_at_cand, wska_cand, List.head?_nil, List.tail_nil,
    Option.isNone_none, Bool.cond_true]
  rfl

theorem step_fg18_keep {w : WSt} {key kbk str sbk cbk out obk npre pbk : List WSym} {x : WSym}
    {xs : List WSym} (hx : x ≠ WSym.vmark) :
    TM2.step wProgram (wcfg .fg18 w (wska key kbk str sbk (x :: xs) cbk out obk npre pbk))
      = some (wcfg .fg19 { w with sym := some x }
          (wska key kbk str sbk (WSym.ssep :: x :: xs) cbk out obk npre pbk)) := by
  show some (TM2.stepAux (wProgram .fg18) w _) = _
  have hb : ((some x == some WSym.vmark) = false) := by
    simp only [beq_eq_false_iff_ne, ne_eq, Option.some.injEq]
    exact hx
  simp only [wProgram, TM2.stepAux, wska_at_cand, wska_cand, List.head?_cons, List.tail_cons,
    hb, Bool.cond_false, Option.isNone_some]
  rfl

theorem step_fg18_vmark {w : WSt} {key kbk str sbk cbk out obk npre pbk : List WSym}
    {xs : List WSym} :
    TM2.step wProgram (wcfg .fg18 w
        (wska key kbk str sbk (WSym.vmark :: xs) cbk out obk npre pbk))
      = some (wcfg .fg19 { w with sym := some WSym.vmark }
          (wska key kbk str sbk (WSym.ssep :: xs) cbk out obk (WSym.vmark :: npre) pbk)) := by
  show some (TM2.stepAux (wProgram .fg18) w _) = _
  simp only [wProgram, TM2.stepAux, wska_at_cand, wska_at_npre, wska_cand, wska_npre,
    List.head?_cons, List.tail_cons, beq_self_eq_true, Bool.cond_true]
  rfl

theorem step_fg20_nil {w : WSt} {key kbk str sbk cand cbk out obk pbk : List WSym} :
    TM2.step wProgram (wcfg .fg20 w (wska key kbk str sbk cand cbk out obk [] pbk))
      = some (wcfg .fg21 { w with sym := none }
          (wska key kbk str sbk (WSym.tok Tok.s :: WSym.ssep :: cand) cbk out obk [] pbk)) := by
  show some (TM2.stepAux (wProgram .fg20) w _) = _
  simp only [wProgram, TM2.stepAux, wska_at_cand, wska_at_npre, wska_cand, wska_npre,
    List.head?_nil, List.tail_nil, Option.isNone_none, Bool.cond_true]
  rfl

theorem step_fg20_mark {w : WSt} {key kbk str sbk cand cbk out obk pbk : List WSym} {x : WSym}
    {xs : List WSym} :
    TM2.step wProgram (wcfg .fg20 w (wska key kbk str sbk cand cbk out obk (x :: xs) pbk))
      = some (wcfg .fg21 { w with sym := some x }
          (wska key kbk str sbk (WSym.tok Tok.s :: WSym.ssep :: x :: cand) cbk out obk xs pbk)) := by
  show some (TM2.stepAux (wProgram .fg20) w _) = _
  simp only [wProgram, TM2.stepAux, wska_at_cand, wska_at_npre, wska_cand, wska_npre,
    List.head?_cons, List.tail_cons, Option.isNone_some, Bool.cond_false, Option.getD_some]
  rfl

/-- A store's symbols are records and separators: never a query mark. -/
theorem storeSyms_no_vmark :
    ∀ (rs : List (List Tok)), ∀ x ∈ storeSyms rs, x ≠ WSym.vmark := by
  intro rs
  induction rs with
  | nil => intro x hx; simp [storeSyms] at hx
  | cons r rs ih =>
    intro x hx
    rw [storeSyms_cons] at hx
    rcases List.mem_append.1 hx with h | h
    · rw [recSyms] at h
      rcases List.mem_append.1 h with h' | h'
      · obtain ⟨t, _, ht⟩ := List.mem_map.1 h'
        rw [← ht]
        simp
      · rw [List.mem_singleton] at h'
        rw [h']
        simp
    · exact ih x h

/-- And so the head of the region the generator hands the iteration is never one. -/
theorem letterStore_head_no_vmark (letters : List Nat) (trailer : List WSym) :
    ∀ x ∈ (letterStore letters ++ WSym.ssep :: trailer).head?, x ≠ WSym.vmark := by
  intro x hx
  rw [letterStore] at hx
  cases hc : storeSyms (letters.map encNat) with
  | nil =>
    rw [hc, List.nil_append, List.head?_cons, Option.mem_some_iff] at hx
    rw [← hx]
    simp
  | cons y ys =>
    rw [hc, List.cons_append, List.head?_cons, Option.mem_some_iff] at hx
    have hy : y ∈ storeSyms (letters.map encNat) := by rw [hc]; exact List.mem_cons_self ..
    rw [← hx]
    exact storeSyms_no_vmark _ y hy

/-- **The fuel, computed**, with the trailer's optional query mark carried through: `mk` is
either nothing or that mark, and it comes out above the letter records. -/
theorem fuelGen_gen (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (letters : List Nat) (mk rest : List WSym) (w : WSt)
    (hmk : mk = [] ∧ (∀ x ∈ rest.head?, x ≠ WSym.vmark) ∨ mk = [WSym.vmark]) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ fuelGenBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length
            (letterStore letters).length states.length letters.length ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] [] (genFrame states sys A letters (mk ++ rest)) [] [] [] [] []))
        (wcfg .it0 w' (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys
            ((encNat (states.length * (letters.length * 2 ^ states.length))).map WSym.tok)
            (mk ++ (letterStore letters ++ WSym.ssep :: rest))) [])) := by
  rw [genFrame, iterFrame, wsk]
  obtain ⟨trailer, htr⟩ : ∃ t, mk ++ rest = t := ⟨_, rfl⟩
  rw [htr]
  set cp := (encListWith encRule sys.rules).map WSym.tok with hcp
  set W := states.length with hW
  set L := letters.length with hLL
  -- the declarations parked and counted
  obtain ⟨w0, h0⟩ := tally_run (src := WStk.cand) (dst := WStk.sbk) (cnt := WStk.key)
    (self := WLbl.fg0) (cont := WLbl.fg1) rfl (by decide) (by decide) (by decide)
    (StopMark.mark (edgeStore A.edges ++ WSym.ssep
      :: (cp ++ WSym.ssep :: (letterStore letters ++ WSym.ssep :: trailer))))
    (stateStore states) (storeSyms_no_ssep _) w
    (wska [] [] [] []
      (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
        :: (cp ++ WSym.ssep :: (letterStore letters ++ WSym.ssep :: trailer)))) [] [] [] [] [])
    rfl
  simp only [wska_at_sbk, wska_at_key, wska_cand, wska_sbk, wska_key, List.append_nil,
    stateStore_count_sep] at h0
  -- the snapshot and the rule list parked
  obtain ⟨w1, h1⟩ := scanStore_run (src := WStk.cand) (dst := WStk.obk) (self := WLbl.fg1)
    (cont := WLbl.fg2) rfl (by decide) (edgeStore A.edges) (storeSyms_no_ssep _)
    (cp ++ WSym.ssep :: (letterStore letters ++ WSym.ssep :: trailer)) w0
    (wska (List.replicate W (WSym.tok Tok.u)) [] [] (stateStore states).reverse
      (edgeStore A.edges ++ WSym.ssep
        :: (cp ++ WSym.ssep :: (letterStore letters ++ WSym.ssep :: trailer))) [] [] [] [] [])
    rfl
  simp only [wska_at_obk, wska_cand, wska_obk, List.append_nil] at h1
  obtain ⟨w2, h2⟩ := scanStore_run (src := WStk.cand) (dst := WStk.cbk) (self := WLbl.fg2)
    (cont := WLbl.fg3) rfl (by decide) cp
    (by rw [hcp]; exact map_tok_ne_mark _ WSym.ssep (by intro t hc; exact absurd hc (by simp)))
    (letterStore letters ++ WSym.ssep :: trailer) w1
    (wska (List.replicate W (WSym.tok Tok.u)) [] [] (stateStore states).reverse
      (cp ++ WSym.ssep :: (letterStore letters ++ WSym.ssep :: trailer)) []
      [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cbk, wska_cand, wska_cbk, List.append_nil] at h2
  -- the letters parked and counted
  obtain ⟨w3, h3⟩ := tally_run (src := WStk.cand) (dst := WStk.pbk) (cnt := WStk.out)
    (self := WLbl.fg3) (cont := WLbl.fg4) rfl (by decide) (by decide) (by decide)
    (StopMark.mark trailer) (letterStore letters) (storeSyms_no_ssep _) w2
    (wska (List.replicate W (WSym.tok Tok.u)) [] [] (stateStore states).reverse
      (letterStore letters ++ WSym.ssep :: trailer) cp.reverse []
      (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_pbk, wska_at_out, wska_cand, wska_pbk, wska_out, List.append_nil,
    letterStore_count_sep] at h3
  -- the doubling accumulator started at one, and doubled once a declaration
  have h4 := step_pushc (k := WStk.str) (x := WSym.tok Tok.u) (L := WLbl.fg4) (L' := WLbl.fg5)
    rfl w3
    (wska (List.replicate W (WSym.tok Tok.u)) [] [] (stateStore states).reverse trailer
      cp.reverse (List.replicate L (WSym.tok Tok.u)) (edgeStore A.edges).reverse []
      (letterStore letters).reverse)
  simp only [wska_at_str, wska_str] at h4
  obtain ⟨j5, w5, hj5, h5⟩ := doubleLoop_run W 1 [] (stateStore states).reverse trailer
    cp.reverse (List.replicate L (WSym.tok Tok.u)) (edgeStore A.edges).reverse
    (letterStore letters).reverse w3
  simp only [List.replicate_one, Nat.one_mul] at h5
  -- the first multiplication
  obtain ⟨j6, w6, hj6, h6⟩ := mul1_run L (2 ^ W) 0 [] (stateStore states).reverse trailer
    cp.reverse (edgeStore A.edges).reverse (letterStore letters).reverse w5
  simp only [List.replicate_zero, Nat.zero_add] at h6
  have h7 := drain_run (src := WStk.str) (self := WLbl.fg11) (cont := WLbl.fg12) rfl
    (List.replicate (2 ^ W) (WSym.tok Tok.u)) w6
    (wska [] (List.replicate (L * 2 ^ W) (WSym.tok Tok.u))
      (List.replicate (2 ^ W) (WSym.tok Tok.u)) (stateStore states).reverse trailer cp.reverse []
      (edgeStore A.edges).reverse [] (letterStore letters).reverse) rfl
  simp only [wska_str, List.length_replicate] at h7
  -- the declarations counted again, off their own records
  obtain ⟨w8, h8⟩ := tally_run (src := WStk.sbk) (dst := WStk.npre) (cnt := WStk.key)
    (self := WLbl.fg12) (cont := WLbl.fg13) rfl (by decide) (by decide) (by decide)
    StopMark.nil (stateStore states).reverse
    (fun x hx => storeSyms_no_ssep _ x (List.mem_reverse.1 hx))
    { sym := none, eq := w6.eq, hit := w6.hit }
    (wska [] (List.replicate (L * 2 ^ W) (WSym.tok Tok.u)) [] (stateStore states).reverse trailer
      cp.reverse [] (edgeStore A.edges).reverse [] (letterStore letters).reverse)
    (by rw [wska_at_sbk, List.append_nil])
  simp only [wska_at_npre, wska_at_key, wska_sbk, wska_npre, wska_key, List.append_nil,
    List.count_reverse, stateStore_count_sep, List.reverse_reverse, List.length_reverse] at h8
  obtain ⟨w9, h9⟩ := xfer_cfg (src := WStk.npre) (dst := WStk.sbk) (self := WLbl.fg13)
    (cont := WLbl.fg14) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states) w8
    (wska (List.replicate W (WSym.tok Tok.u)) (List.replicate (L * 2 ^ W) (WSym.tok Tok.u)) []
      [] trailer cp.reverse [] (edgeStore A.edges).reverse (stateStore states)
      (letterStore letters).reverse) rfl
  simp only [wska_at_sbk, wska_npre, wska_sbk, List.append_nil] at h9
  -- the second multiplication
  obtain ⟨j10, w10, hj10, h10⟩ := mul2_run W (L * 2 ^ W) 0 (stateStore states).reverse trailer
    cp.reverse [] (edgeStore A.edges).reverse (letterStore letters).reverse w9
  simp only [List.replicate_zero, Nat.zero_add] at h10
  have h11 := drain_run (src := WStk.kbk) (self := WLbl.fg17) (cont := WLbl.fg18) rfl
    (List.replicate (L * 2 ^ W) (WSym.tok Tok.u)) w10
    (wska [] (List.replicate (L * 2 ^ W) (WSym.tok Tok.u))
      (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)) (stateStore states).reverse trailer
      cp.reverse [] (edgeStore A.edges).reverse [] (letterStore letters).reverse) rfl
  simp only [wska_kbk, List.length_replicate] at h11
  -- and the frame built, with the count in it
  obtain ⟨w12, h12⟩ : ∃ w12, TM2.step wProgram (wcfg .fg18
      { sym := none, eq := w10.eq, hit := w10.hit }
      (wska [] [] (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)) (stateStore states).reverse
        trailer cp.reverse [] (edgeStore A.edges).reverse [] (letterStore letters).reverse))
      = some (wcfg .fg19 w12
        (wska [] [] (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u))
          (stateStore states).reverse (WSym.ssep :: rest) cp.reverse []
          (edgeStore A.edges).reverse mk (letterStore letters).reverse)) := by
    rcases hmk with ⟨hmk0, hrest⟩ | hmk1
    · subst hmk0
      rw [List.nil_append] at htr
      subst htr
      cases rest with
      | nil => exact Exists.intro _ step_fg18_nil
      | cons x xs => exact Exists.intro _ (step_fg18_keep (hrest x (by simp)))
    · subst hmk1
      rw [← htr, List.singleton_append]
      exact Exists.intro _ step_fg18_vmark
  obtain ⟨w13, h13⟩ := xfer_cfg (src := WStk.pbk) (dst := WStk.cand) (self := WLbl.fg19)
    (cont := WLbl.fg20) (upd := fun w => { w with sym := none }) rfl (by decide)
    (letterStore letters).reverse w12
    (wska [] [] (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)) (stateStore states).reverse
      (WSym.ssep :: rest) cp.reverse [] (edgeStore A.edges).reverse mk
      (letterStore letters).reverse) rfl
  simp only [wska_at_cand, wska_pbk, wska_cand, List.reverse_reverse, List.length_reverse] at h13
  obtain ⟨w14, h14⟩ : ∃ w14, TM2.step wProgram (wcfg .fg20 w13
      (wska [] [] (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)) (stateStore states).reverse
        (letterStore letters ++ WSym.ssep :: rest) cp.reverse [] (edgeStore A.edges).reverse mk
        []))
      = some (wcfg .fg21 w14
        (wska [] [] (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u))
          (stateStore states).reverse
          (WSym.tok Tok.s :: WSym.ssep :: (mk ++ (letterStore letters ++ WSym.ssep :: rest)))
          cp.reverse [] (edgeStore A.edges).reverse [] [])) := by
    rcases hmk with ⟨hmk0, _⟩ | hmk1
    · subst hmk0
      rw [List.nil_append]
      exact Exists.intro _ step_fg20_nil
    · subst hmk1
      rw [List.singleton_append]
      exact Exists.intro _ step_fg20_mark
  obtain ⟨w15, h15⟩ := xfer_cfg (src := WStk.str) (dst := WStk.cand) (self := WLbl.fg21)
    (cont := WLbl.fg22) (upd := fun w => { w with sym := none }) rfl (by decide)
    (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)) w14
    (wska [] [] (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)) (stateStore states).reverse
      (WSym.tok Tok.s :: WSym.ssep :: (mk ++ (letterStore letters ++ WSym.ssep :: rest))) cp.reverse
      [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_str, wska_cand, List.reverse_replicate,
    List.length_replicate] at h15
  have h16 := step_push2 (k := WStk.cand) (x := WSym.xmark) (y := WSym.ssep) (L := WLbl.fg22)
    (L' := WLbl.fg23) rfl w15
    (wska [] [] [] (stateStore states).reverse
      (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)
        ++ WSym.tok Tok.s :: WSym.ssep :: (mk ++ (letterStore letters ++ WSym.ssep :: rest)))
      cp.reverse [] (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h16
  obtain ⟨w17, h17⟩ := xfer_cfg (src := WStk.cbk) (dst := WStk.cand) (self := WLbl.fg23)
    (cont := WLbl.fg24) (upd := fun w => { w with sym := none }) rfl (by decide) cp.reverse w15
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: WSym.xmark :: (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)
        ++ WSym.tok Tok.s :: WSym.ssep :: (mk ++ (letterStore letters ++ WSym.ssep :: rest))))
      cp.reverse [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_cand, wska_cbk, wska_cand, List.reverse_reverse, List.length_reverse] at h17
  have h18 := step_pushc (k := WStk.cand) (x := WSym.ssep) (L := WLbl.fg24) (L' := WLbl.fg25)
    rfl w17
    (wska [] [] [] (stateStore states).reverse
      (cp ++ WSym.ssep :: WSym.xmark :: (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)
        ++ WSym.tok Tok.s :: WSym.ssep :: (mk ++ (letterStore letters ++ WSym.ssep :: rest)))) []
      [] (edgeStore A.edges).reverse [] [])
  simp only [wska_at_cand, wska_cand] at h18
  obtain ⟨w19, h19⟩ := xfer_cfg (src := WStk.obk) (dst := WStk.str) (self := WLbl.fg25)
    (cont := WLbl.fg26) (upd := fun w => { w with sym := none }) rfl (by decide)
    (edgeStore A.edges).reverse w17
    (wska [] [] [] (stateStore states).reverse
      (WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)
          ++ WSym.tok Tok.s :: WSym.ssep :: (mk ++ (letterStore letters ++ WSym.ssep :: rest))))) []
      [] (edgeStore A.edges).reverse [] []) rfl
  simp only [wska_at_str, wska_obk, wska_str, List.reverse_reverse, List.append_nil,
    List.length_reverse] at h19
  obtain ⟨w20, h20⟩ := xfer_cfg (src := WStk.sbk) (dst := WStk.cand) (self := WLbl.fg26)
    (cont := WLbl.it0) (upd := fun w => { w with sym := none }) rfl (by decide)
    (stateStore states).reverse w19
    (wska [] [] (edgeStore A.edges) (stateStore states).reverse
      (WSym.ssep :: (cp ++ WSym.ssep :: WSym.xmark
        :: (List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u)
          ++ WSym.tok Tok.s :: WSym.ssep :: (mk ++ (letterStore letters ++ WSym.ssep :: rest))))) []
      [] [] [] []) rfl
  simp only [wska_at_cand, wska_sbk, wska_cand, List.reverse_reverse, List.length_reverse] at h20
  have hfuel : (encNat (W * (L * 2 ^ W))).map WSym.tok
      = List.replicate (W * (L * 2 ^ W)) (WSym.tok Tok.u) ++ [WSym.tok Tok.s] :=
    encNat_map_tok _
  rw [hfuel, List.append_assoc, List.cons_append, List.nil_append]
  have c1 := RunsTo.trans h0 (RunsTo.trans h1 (RunsTo.trans h2 h3))
  have c2 := RunsTo.trans c1 (RunsTo.trans (RunsTo.one h4) (RunsTo.trans h5 h6))
  have c3 := RunsTo.trans c2 (RunsTo.trans h7 (RunsTo.trans h8 h9))
  have c4 := RunsTo.trans c3 (RunsTo.trans h10 (RunsTo.trans h11 (RunsTo.one h12)))
  have c5 := RunsTo.trans c4 (RunsTo.trans h13 (RunsTo.trans (RunsTo.one h14) h15))
  have c6 := RunsTo.trans c5 (RunsTo.trans (RunsTo.one h16) (RunsTo.trans h17 (RunsTo.one h18)))
  have c7 := RunsTo.trans c6 (RunsTo.trans h19 h20)
  refine ⟨_, _, ?_, c7⟩
  have hsm : ((stateStore states).reverse).length = (stateStore states).length :=
    List.length_reverse ..
  have hsl : ((edgeStore A.edges).reverse).length = (edgeStore A.edges).length :=
    List.length_reverse ..
  have hcpl : cp.reverse.length = cp.length := List.length_reverse ..
  have hls : ((letterStore letters).reverse).length = (letterStore letters).length :=
    List.length_reverse ..
  have hsts : (stateStore states).length = (stateStore states).length := rfl
  simp only [fuelGenBound, fuelDigBound, fuelDoubleBound, fuelMulBound, fuelFrameBound]
  omega

/-- **The generator, mark-free**: the trailer comes back below the letter records, exactly as it
went in. -/
theorem fuelGen_run (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (letters : List Nat) (trailer : List WSym) (w : WSt)
    (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ fuelGenBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length
            (letterStore letters).length states.length letters.length ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] [] (genFrame states sys A letters trailer) [] [] [] [] []))
        (wcfg .it0 w' (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys
            ((encNat (states.length * (letters.length * 2 ^ states.length))).map WSym.tok)
            (letterStore letters ++ WSym.ssep :: trailer)) [])) := by
  obtain ⟨j, w', hj, hrun⟩ := fuelGen_gen states sys A letters [] trailer w (Or.inl ⟨rfl, htr⟩)
  rw [List.nil_append, List.nil_append] at hrun
  exact ⟨j, w', hj, hrun⟩

/-- **And with the query's mark on the trailer**: the same run, at the same charge, with the mark
lifted above the letter records — where the iteration's stop reads it. -/
theorem fuelGenQ_run (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (letters : List Nat) (rest : List WSym) (w : WSt) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ fuelGenBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length
            (letterStore letters).length states.length letters.length ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] []
          (genFrame states sys A letters (WSym.vmark :: rest)) [] [] [] [] []))
        (wcfg .it0 w' (wsk [] [] (edgeStore A.edges) []
          (iterFrame states sys
            ((encNat (states.length * (letters.length * 2 ^ states.length))).map WSym.tok)
            (WSym.vmark :: (letterStore letters ++ WSym.ssep :: rest))) [])) := by
  obtain ⟨j, w', hj, hrun⟩ :=
    fuelGen_gen states sys A letters [WSym.vmark] rest w (Or.inr rfl)
  rw [List.singleton_append, List.singleton_append] at hrun
  exact ⟨j, w', hj, hrun⟩

/-! ## From the prepared query regions to a saturated store

The generator's exit **is** the saturation loop's entry, so the two compose into one run: no fuel
anywhere in the input, and a saturated edge store at the halt.

What the letter scope is, stated plainly: the letters arrive as a **canonical counted letter
region** — `letterStore letters`, the same encoding the replacement-word machinery already uses —
sitting between the rule list and the trailer, and the generator counts its records. That region
is part of the *prepared* query data: reading it out of a raw query is the validator's job, and
that integration is **not** done here. Everything else the fuel needs is the declaration records,
which were already in the frame.

The uniform round obligations are visible in the hypotheses: `roundRuns` for every table the
rounds reach (one round's charge `RD` and the intermediate record bound `TB`), the closure of that
predicate under a round, and the finite-universe facts
`Saturation.satClosed_saturate_of_le` needs. -/

/-- **One run, from the prepared canonical query regions to a saturated edge store.** The input
is the declaration records, the edge snapshot, the system's canonically encoded counted rule list,
the canonical letter records and a trailer — and **no fuel**. The machine counts the declarations
and the letters off their own records, doubles once per declaration, multiplies twice, writes the
count where the saturation loop reads it, and runs that many rounds.

What it halts with denotes `Saturation.saturate` at the finite-universe round bound, which
`Saturation.satClosed_saturate_of_le` makes `Saturation.SatClosed` — a saturated store, member for
member, duplicate-free, with the rule list, the letter records and the trailer handed back.

This is **not** an end-to-end query decision: nothing here reads a raw query, decides acceptance,
or claims a complexity class. The time bound is explicit and exponential in the declaration
count, as the fuel itself is. -/
theorem satQuery_machine (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (RD TB : Nat)
    (trailer : List WSym) (w : WSt) (htr : ∀ x ∈ trailer.head?, x ≠ WSym.vmark)
    (P : Automaton (Nat ⊕ Nat) Nat → Prop)
    (hruns : ∀ B, P B →
      roundRuns states sys RD TB (letterStore letters ++ WSym.ssep :: trailer) B)
    (hclosed : ∀ (B : Automaton (Nat ⊕ Nat) Nat) (es : List (Edge (Nat ⊕ Nat) Nat)), P B →
      (∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) → es.Nodup →
      (edgeStore es).length ≤ TB → P ⟨es, B.final⟩)
    (hA : P A) (hnd : A.edges.Nodup) (hTB : (edgeStore A.edges).length ≤ TB)
    (huniv : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states) :
    ∃ (j : Nat) (w' : WSt) (es : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ fuelGenBound (stateStore states).length (edgeStore A.edges).length
            ((encListWith encRule sys.rules).map WSym.tok).length
            (letterStore letters).length states.length letters.length
          + satIterBound (stateStore states).length
              ((encListWith encRule sys.rules).map WSym.tok).length TB RD
              (states.length * (letters.length * 2 ^ states.length)) ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] [] (genFrame states sys A letters trailer) [] [] [] [] []))
        (whlt w' (wsk [] [] (edgeStore es) []
          (iterFrame states sys ((encNat 0).map WSym.tok)
            (letterStore letters ++ WSym.ssep :: trailer)) [])) ∧
      (∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))).edges) ∧
      Saturation.SatClosed sys (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))) ∧
      es.Nodup ∧ (edgeStore es).length ≤ TB := by
  obtain ⟨j1, w1, hj1, h1⟩ := fuelGen_run states sys A letters trailer w htr
  obtain ⟨j2, w2, es, hj2, h2, hmem, hsat, hnde, hTBe⟩ :=
    satIter_satClosed states letters sys A RD TB
      (states.length * (letters.length * 2 ^ states.length))
      (letterStore letters ++ WSym.ssep :: trailer) w1
      (letterStore_head_no_vmark letters trailer) P hruns hclosed hA hnd hTB huniv hsource
      hpop hroots (le_refl _)
  exact ⟨j1 + j2, w2, es, by omega, RunsTo.trans h1 h2, hmem, hsat, hnde, hTBe⟩

end Silmaril.Proofs.Computability.Pds.Store

end
