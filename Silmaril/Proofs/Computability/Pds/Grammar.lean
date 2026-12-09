module

public import Silmaril.Computability.Pds.Grammar.Defs
public import Silmaril.Proofs.Computability.Pds.Schema

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Grammar

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Turing

/-! ## The stacks -/

theorem upd_inp (bs bs' : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    Function.update (stks bs o cs) Stk.inp bs' = stks bs' o cs := by
  funext k
  cases k with
  | inp =>
    show (if h : Stk.inp = Stk.inp then _ else _) = _
    simp [stks]
  | out =>
    show (if h : Stk.out = Stk.inp then _ else _) = _
    simp [stks]
  | ctr d =>
    show (if h : Stk.ctr d = Stk.inp then _ else _) = _
    simp [stks]

theorem upd_out (bs : List Bool) (o o' : List Bool) (cs : Ctr → List Unit) :
    Function.update (stks bs o cs) Stk.out o' = stks bs o' cs := by
  funext k
  cases k with
  | inp =>
    show (if h : Stk.inp = Stk.out then _ else _) = _
    simp [stks]
  | out =>
    show (if h : Stk.out = Stk.out then _ else _) = _
    simp [stks]
  | ctr d =>
    show (if h : Stk.ctr d = Stk.out then _ else _) = _
    simp [stks]

theorem upd_ctr (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) (d : Ctr)
    (v : List Unit) :
    Function.update (stks bs o cs) (Stk.ctr d) v = stks bs o (Function.update cs d v) := by
  funext k
  cases k with
  | inp =>
    show (if h : Stk.inp = Stk.ctr d then _ else _) = _
    simp [stks]
  | out =>
    show (if h : Stk.out = Stk.ctr d then _ else _) = _
    simp [stks]
  | ctr d' =>
    show (if h : Stk.ctr d' = Stk.ctr d then _ else _) = _
    by_cases h : d' = d
    · subst h
      simp [stks]
    · simp [stks, h]

/-! ## The counters -/

theorem ctr_self (cs : Ctr → List Unit) (d : Ctr) (v : List Unit) :
    Function.update cs d v d = v := Function.update_self d v cs

theorem ctr_idem (cs : Ctr → List Unit) (d : Ctr) (v w : List Unit) :
    Function.update (Function.update cs d v) d w = Function.update cs d w := by
  simp [Function.update_idem]

theorem ctr_eq_self (cs : Ctr → List Unit) (d : Ctr) (h : cs d = []) :
    Function.update cs d [] = cs := by
  funext x
  by_cases hx : x = d
  · subst hx
    rw [ctr_self]
    exact h.symm
  · exact Function.update_of_ne hx _ _

/-! ## The transitions of the emitted statements

Each proved once, against a hypothesis of the form `M L = pairFirst next`, for an arbitrary
machine over these stacks. -/

section Steps

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

theorem step_pairFirst_cons (L next : Λ) (hL : M L = pairFirst next) (s : St) (b : Bool)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L (b :: bs) o cs) = some (cfg (.got b) next bs (b :: o) cs) := by
  show some (TM2.stepAux (M L) s (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some next) (St.got b)
      (Function.update (Function.update (stks (b :: bs) o cs) Stk.inp bs) Stk.out
        (b :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_pairFirst_nil (L next : Λ) (hL : M L = pairFirst next) (s : St) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg s L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) s (stks [] o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
  rw [upd_inp]
  rfl

theorem step_numSecond_unit (L again cont : Λ) (hL : M L = numSecond again cont)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (false :: bs) o cs)
      = some (cfg .start again bs (false :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (false :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some again) St.start
      (Function.update (Function.update (stks (false :: bs) o cs) Stk.inp bs) Stk.out
        (false :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_numSecond_term (L again cont : Λ) (hL : M L = numSecond again cont)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (true :: bs) o cs)
      = some (cfg .start cont bs (true :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (true :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (Function.update (stks (true :: bs) o cs) Stk.inp bs) Stk.out
        (true :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_numSecond_nil (L again cont : Λ) (hL : M L = numSecond again cont) (b : Bool)
    (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got b) L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) (St.got b) (stks [] o cs)) = _
  rw [hL]
  cases b with
  | false =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
    rw [upd_inp]
    rfl
  | true =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
    rw [upd_inp]
    rfl

theorem step_numSecond_bad (L again cont : Λ) (hL : M L = numSecond again cont) (b : Bool)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_numSecondCtr_unit (L again cont : Λ) (d : Ctr)
    (hL : M L = numSecondCtr d again cont) (bs : List Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (false :: bs) o cs)
      = some (cfg .start again bs (false :: o) (Function.update cs d (() :: cs d))) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (false :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some again) St.start
      (Function.update (Function.update (Function.update (stks (false :: bs) o cs) Stk.inp bs)
        Stk.out (false :: o)) (Stk.ctr d) (() :: cs d))) = _
  rw [upd_inp, upd_out, upd_ctr]
  rfl

theorem step_numSecondCtr_term (L again cont : Λ) (d : Ctr)
    (hL : M L = numSecondCtr d again cont) (bs : List Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (true :: bs) o cs)
      = some (cfg .start cont bs (true :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (true :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (Function.update (stks (true :: bs) o cs) Stk.inp bs) Stk.out
        (true :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_numSecondCtr_nil (L again cont : Λ) (d : Ctr)
    (hL : M L = numSecondCtr d again cont) (b : Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got b) L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) (St.got b) (stks [] o cs)) = _
  rw [hL]
  cases b with
  | false =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
    rw [upd_inp]
    rfl
  | true =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
    rw [upd_inp]
    rfl

theorem step_numSecondCtr_bad (L again cont : Λ) (d : Ctr)
    (hL : M L = numSecondCtr d again cont) (b : Bool) (bs : List Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_loopCtr_cons (L el cont : Λ) (d : Ctr) (hL : M L = loopCtr d el cont) (s : St)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) (t : List Unit)
    (h : cs d = () :: t) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start el bs o (Function.update cs d t)) := by
  have hcs : stks bs o cs (Stk.ctr d) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, loopCtr]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_loopCtr_nil (L el cont : Λ) (d : Ctr) (hL : M L = loopCtr d el cont) (s : St)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) (h : cs d = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start cont bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr d) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, loopCtr]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs d h]
  rfl

theorem step_tagSecond_left (L left right : Λ) (hL : M L = tagSecond left right)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (false :: bs) o cs)
      = some (cfg .start left bs (false :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (false :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some left) St.start
      (Function.update (Function.update (stks (false :: bs) o cs) Stk.inp bs) Stk.out
        (false :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_tagSecond_right (L left right : Λ) (hL : M L = tagSecond left right)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (true :: bs) o cs)
      = some (cfg .start right bs (true :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (true :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some right) St.start
      (Function.update (Function.update (stks (true :: bs) o cs) Stk.inp bs) Stk.out
        (true :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_tagSecond_nil (L left right : Λ) (hL : M L = tagSecond left right) (b : Bool)
    (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got b) L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) (St.got b) (stks [] o cs)) = _
  rw [hL]
  cases b with
  | false =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
    rw [upd_inp]
    rfl
  | true =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
    rw [upd_inp]
    rfl

theorem step_tagSecond_bad (L left right : Λ) (hL : M L = tagSecond left right) (b : Bool)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_finish_nil (L : Λ) (hL : M L = finishStmt) (s : St) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg s L [] o cs) = some (hlt .accept [] o cs) := by
  show some (TM2.stepAux (M L) s (stks [] o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.accept
      (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
  rw [upd_inp]
  rfl

theorem step_finish_cons (L : Λ) (hL : M L = finishStmt) (s : St) (b : Bool)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) s (stks (b :: bs) o cs)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem halted_hlt (s : St) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    Halted M (hlt s bs o cs) := rfl

theorem accepts_hlt (s : St) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    accepts (Λ := Λ) (hlt s bs o cs) = (s == St.accept) := rfl

end Steps

/-! ## Data lemmas about the shapes -/

theorem length_encNum (m : Nat) : (encNum m).length = 2 * m + 2 :=
  Silmaril.Proofs.Computability.Pds.Schema.length_numBits m

theorem encNum_eq (m : Nat) :
    encNum m = tokensBits (List.replicate m Tok.u) ++ [false, true] :=
  Silmaril.Computability.Pds.ListStage.numBits_eq m

theorem specNum_sound (bs : List Bool) (m : Nat) (rest : List Bool)
    (h : specNum bs = some (m, rest)) : bs = encNum m ++ rest :=
  Silmaril.Proofs.Computability.Pds.ListStage.decNatBits_sound bs.length bs le_rfl m rest h

theorem decCountB_length {α : Type} (D : List Bool → Option (α × List Bool)) :
    ∀ (n : Nat) (bs : List Bool) (as : List α) (rest : List Bool),
      decCountB D n bs = some (as, rest) → as.length = n := by
  intro n
  induction n with
  | zero =>
    intro bs as rest h
    rw [decCountB] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    rfl
  | succ n ih =>
    intro bs as rest h
    rw [decCountB] at h
    cases hd : D bs with
    | none => simp [hd] at h
    | some p =>
      simp only [hd] at h
      cases hc : decCountB D n p.2 with
      | none => simp [hc] at h
      | some q =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ih p.2 q.1 q.2 hc]

theorem decCountB_sound {α : Type} (D : List Bool → Option (α × List Bool))
    (e : α → List Bool) (hD : ∀ a bs rest, D bs = some (a, rest) → bs = e a ++ rest) :
    ∀ (n : Nat) (bs : List Bool) (as : List α) (rest : List Bool),
      decCountB D n bs = some (as, rest) → bs = as.flatMap e ++ rest := by
  intro n
  induction n with
  | zero =>
    intro bs as rest h
    rw [decCountB] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    simp
  | succ n ih =>
    intro bs as rest h
    rw [decCountB] at h
    cases hd : D bs with
    | none => simp [hd] at h
    | some p =>
      simp only [hd] at h
      cases hc : decCountB D n p.2 with
      | none => simp [hc] at h
      | some q =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2, List.flatMap_cons, List.append_assoc, ← ih p.2 q.1 q.2 hc]
        exact hD p.1 bs p.2 hd

theorem elemsCost_le {α : Type} (c : α → Nat) (e : α → List Bool)
    (hc : ∀ a, c a ≤ 2 * (e a).length) :
    ∀ as : List α, elemsCost c as ≤ 2 * (as.flatMap e).length + as.length := by
  intro as
  induction as with
  | nil => simp [elemsCost]
  | cons a as ih =>
    rw [elemsCost, List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hc a
    omega

/-! ## The unary atom -/

section Unary

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {L1 L2 cont : Λ}

theorem num_ticks (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecond L1 cont) :
    ∀ (m : Nat) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      RunsTo M (2 * m) (cfg .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) o cs)
        (cfg .start L1 bs ((tokensBits (List.replicate m Tok.u)).reverse ++ o) cs) := by
  intro m
  induction m with
  | zero =>
    intro bs o cs
    simpa [tokensBits] using RunsTo.refl M (cfg .start L1 bs o cs)
  | succ m ih =>
    intro bs o cs
    have hbits : tokensBits (List.replicate (m + 1) Tok.u) ++ bs
        = false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs) := by
      simp only [List.replicate_succ, tokensBits, List.flatMap_cons, tokenBits,
        List.cons_append, List.nil_append]
    have hout : (tokensBits (List.replicate (m + 1) Tok.u)).reverse ++ o
        = (tokensBits (List.replicate m Tok.u)).reverse ++ (false :: false :: o) := by
      simp only [List.replicate_succ, tokensBits, List.flatMap_cons, tokenBits,
        List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc]
    rw [hbits, hout]
    have hstep : RunsTo M (1 + 1)
        (cfg .start L1 (false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs)) o cs)
        (cfg .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) (false :: false :: o)
          cs) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false _ o cs))
        (RunsTo.one (step_numSecond_unit L2 L1 cont h2 _ (false :: o) cs))
    have h := RunsTo.trans hstep (ih bs (false :: false :: o) cs)
    have hc : 1 + 1 + 2 * m = 2 * (m + 1) := by omega
    rw [hc] at h
    exact h

/-- **The unary atom's run**: exactly `2 * m + 2` transitions to the continuation, the
consumed bits reversed on the output stack, the counters untouched. -/
theorem num_run (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecond L1 cont) (m : Nat)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    RunsTo M (2 * m + 2) (cfg .start L1 (encNum m ++ bs) o cs)
      (cfg .start cont bs ((encNum m).reverse ++ o) cs) := by
  have hout : (encNum m).reverse ++ o
      = true :: false :: ((tokensBits (List.replicate m Tok.u)).reverse ++ o) := by
    rw [encNum_eq]
    simp [List.reverse_append]
  rw [hout, encNum_eq, List.append_assoc]
  refine RunsTo.trans (num_ticks h1 h2 m ([false, true] ++ bs) o cs) ?_
  exact RunsTo.trans
    (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false _ _ cs))
    (RunsTo.one (step_numSecond_term L2 L1 cont h2 bs _ cs))

/-- **The unary atom's rejection**, within `|bits| + 2` transitions. -/
theorem num_fail (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecond L1 cont) :
    ∀ (k : Nat) (bs : List Bool), bs.length ≤ k → specNum bs = none →
      ∀ (o : List Bool) (cs : Ctr → List Unit),
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ bs.length + 2 ∧
            RunsTo M j (cfg .start L1 bs o cs) (hlt .reject bs' o' cs') := by
  intro k
  induction k with
  | zero =>
    intro bs hlen _ o cs
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil L1 L2 h1 .start o cs)⟩
  | succ k ih =>
    intro bs hlen h o cs
    match bs with
    | [] => exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil L1 L2 h1 .start o cs)⟩
    | [b] =>
      exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start b [] o cs))
        (RunsTo.one (step_numSecond_nil L2 L1 cont h2 b (b :: o) cs))⟩
    | true :: b :: bs' =>
      exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start true (b :: bs') o cs))
        (RunsTo.one (step_numSecond_bad L2 L1 cont h2 b bs' (true :: o) cs))⟩
    | false :: true :: bs' =>
      rw [specNum, Stage.decNatBits] at h
      exact absurd h (by simp)
    | false :: false :: bs' =>
      have h' : specNum bs' = none := by
        rw [specNum, Stage.decNatBits] at h
        cases hd : Stage.decNatBits bs' with
        | none => exact hd
        | some p => rw [hd] at h; exact absurd h (by simp)
      have hlen' : bs'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      obtain ⟨j, bs'', o', cs', hj, hrun⟩ := ih bs' hlen' h' (false :: false :: o) cs
      refine ⟨1 + 1 + j, bs'', o', cs', ?_, RunsTo.trans (RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false (false :: bs') o cs))
        (RunsTo.one (step_numSecond_unit L2 L1 cont h2 bs' (false :: o) cs))) hrun⟩
      simp only [List.length_cons]
      omega

end Unary

/-! ## The length prefix: a unary atom that ticks a counter -/

section UnaryCtr

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {L1 L2 cont : Λ} {d : Ctr}

theorem numCtr_ticks (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecondCtr d L1 cont) :
    ∀ (m : Nat) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      RunsTo M (2 * m) (cfg .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) o cs)
        (cfg .start L1 bs ((tokensBits (List.replicate m Tok.u)).reverse ++ o)
          (Function.update cs d (List.replicate m () ++ cs d))) := by
  intro m
  induction m with
  | zero =>
    intro bs o cs
    have hcs : Function.update cs d (List.replicate 0 () ++ cs d) = cs := by
      funext x
      by_cases hx : x = d
      · subst hx; rw [ctr_self]; simp
      · exact Function.update_of_ne hx _ _
    rw [hcs]
    simpa [tokensBits] using RunsTo.refl M (cfg .start L1 bs o cs)
  | succ m ih =>
    intro bs o cs
    have hbits : tokensBits (List.replicate (m + 1) Tok.u) ++ bs
        = false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs) := by
      simp only [List.replicate_succ, tokensBits, List.flatMap_cons, tokenBits,
        List.cons_append, List.nil_append]
    have hout : (tokensBits (List.replicate (m + 1) Tok.u)).reverse ++ o
        = (tokensBits (List.replicate m Tok.u)).reverse ++ (false :: false :: o) := by
      simp only [List.replicate_succ, tokensBits, List.flatMap_cons, tokenBits,
        List.cons_append, List.nil_append, List.reverse_cons, List.append_assoc]
    rw [hbits, hout]
    have hstep : RunsTo M (1 + 1)
        (cfg .start L1 (false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs)) o cs)
        (cfg .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) (false :: false :: o)
          (Function.update cs d (() :: cs d))) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false _ o cs))
        (RunsTo.one (step_numSecondCtr_unit L2 L1 cont d h2 _ (false :: o) cs))
    have h := RunsTo.trans hstep
      (ih bs (false :: false :: o) (Function.update cs d (() :: cs d)))
    have hcs : Function.update (Function.update cs d (() :: cs d)) d
          (List.replicate m () ++ Function.update cs d (() :: cs d) d)
        = Function.update cs d (List.replicate (m + 1) () ++ cs d) := by
      rw [ctr_idem, ctr_self]
      refine congrArg (Function.update cs d) ?_
      refine Machine.unit_list_eq _ _ ?_
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega
    rw [hcs] at h
    have hc : 1 + 1 + 2 * m = 2 * (m + 1) := by omega
    rw [hc] at h
    exact h

/-- **The length prefix's run**: exactly `2 * n + 2` transitions, `n` ticks pushed on the
counter, the consumed bits reversed on the output stack. -/
theorem numCtr_run (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecondCtr d L1 cont) (n : Nat)
    (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit) :
    RunsTo M (2 * n + 2) (cfg .start L1 (encNum n ++ bs) o cs)
      (cfg .start cont bs ((encNum n).reverse ++ o)
        (Function.update cs d (List.replicate n () ++ cs d))) := by
  have hout : (encNum n).reverse ++ o
      = true :: false :: ((tokensBits (List.replicate n Tok.u)).reverse ++ o) := by
    rw [encNum_eq]
    simp [List.reverse_append]
  rw [hout, encNum_eq, List.append_assoc]
  refine RunsTo.trans (numCtr_ticks h1 h2 n ([false, true] ++ bs) o cs) ?_
  exact RunsTo.trans
    (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false _ _ _))
    (RunsTo.one (step_numSecondCtr_term L2 L1 cont d h2 bs _ _))

/-- **The length prefix's rejection**, within `|bits| + 2` transitions. -/
theorem numCtr_fail (h1 : M L1 = pairFirst L2) (h2 : M L2 = numSecondCtr d L1 cont) :
    ∀ (k : Nat) (bs : List Bool), bs.length ≤ k → specNum bs = none →
      ∀ (o : List Bool) (cs : Ctr → List Unit),
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ bs.length + 2 ∧
            RunsTo M j (cfg .start L1 bs o cs) (hlt .reject bs' o' cs') := by
  intro k
  induction k with
  | zero =>
    intro bs hlen _ o cs
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil L1 L2 h1 .start o cs)⟩
  | succ k ih =>
    intro bs hlen h o cs
    match bs with
    | [] => exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil L1 L2 h1 .start o cs)⟩
    | [b] =>
      exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start b [] o cs))
        (RunsTo.one (step_numSecondCtr_nil L2 L1 cont d h2 b (b :: o) cs))⟩
    | true :: b :: bs' =>
      exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start true (b :: bs') o cs))
        (RunsTo.one (step_numSecondCtr_bad L2 L1 cont d h2 b bs' (true :: o) cs))⟩
    | false :: true :: bs' =>
      rw [specNum, Stage.decNatBits] at h
      exact absurd h (by simp)
    | false :: false :: bs' =>
      have h' : specNum bs' = none := by
        rw [specNum, Stage.decNatBits] at h
        cases hd : Stage.decNatBits bs' with
        | none => exact hd
        | some p => rw [hd] at h; exact absurd h (by simp)
      have hlen' : bs'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      obtain ⟨j, bs'', o', cs', hj, hrun⟩ :=
        ih bs' hlen' h' (false :: false :: o) (Function.update cs d (() :: cs d))
      refine ⟨1 + 1 + j, bs'', o', cs', ?_, RunsTo.trans (RunsTo.trans
        (RunsTo.one (step_pairFirst_cons L1 L2 h1 .start false (false :: bs') o cs))
        (RunsTo.one (step_numSecondCtr_unit L2 L1 cont d h2 bs' (false :: o) cs))) hrun⟩
      simp only [List.length_cons]
      omega

end UnaryCtr

/-! ## The product -/

section Prod

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α β : Type}

theorem prod_sound (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B) :
    ∀ (p : α × β) (bs rest : List Bool), prodSpec A.spec B.spec bs = some (p, rest) →
      bs = encProd A.enc B.enc p ++ rest := by
  intro p bs rest h
  rw [prodSpec] at h
  cases ha : A.spec bs with
  | none => simp [ha] at h
  | some u =>
    simp only [ha] at h
    cases hb : B.spec u.2 with
    | none => simp [hb] at h
    | some v =>
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encProd]
      rw [List.append_assoc, ← hB.sound v.1 u.2 v.2 hb]
      exact hA.sound u.1 bs u.2 ha

theorem prod_cost_le (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B) :
    ∀ p : α × β, costProd A.cost B.cost p ≤ 2 * (encProd A.enc B.enc p).length := by
  intro p
  simp only [costProd, encProd, List.length_append]
  have h1 := hA.cost_le p.1
  have h2 := hB.cost_le p.2
  omega

/-- **The product's run**: the two fields' runs chained, their costs added, the consumed bits
of both reversed on the output stack. -/
theorem prod_run (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B) (hAB : A.exit = B.entry) :
    ∀ (p : α × β) (bs rest : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      prodSpec A.spec B.spec bs = some (p, rest) →
      (∀ d, usesOr A.uses B.uses d = true → cs d = []) →
        RunsTo M (costProd A.cost B.cost p) (cfg .start A.entry bs o cs)
          (cfg .start B.exit rest ((encProd A.enc B.enc p).reverse ++ o) cs) := by
  intro p bs rest o cs h hframe
  rw [prodSpec] at h
  cases ha : A.spec bs with
  | none => simp [ha] at h
  | some u =>
    simp only [ha] at h
    cases hb : B.spec u.2 with
    | none => simp [hb] at h
    | some v =>
      simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encProd, costProd, List.reverse_append]
      have hrunA := hA.run u.1 bs u.2 o cs ha
        (fun d hd => hframe d (by simp [usesOr, hd]))
      rw [hAB] at hrunA
      have hrunB := hB.run v.1 u.2 v.2 ((A.enc u.1).reverse ++ o) cs hb
        (fun d hd => hframe d (by simp [usesOr, hd]))
      have h3 := RunsTo.trans hrunA hrunB
      rw [← List.append_assoc] at h3
      exact h3

/-- **The product's rejection**: either the first field fails, or it succeeds and the second
fails after it — and the bound stays linear because the costs are. -/
theorem prod_rej (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B) (hAB : A.exit = B.entry) :
    ∀ (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      prodSpec A.spec B.spec bs = none →
      (∀ d, usesOr A.uses B.uses d = true → cs d = []) →
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ 2 * bs.length + 2 ∧
            RunsTo M j (cfg .start A.entry bs o cs) (hlt .reject bs' o' cs') := by
  intro bs o cs h hframe
  rw [prodSpec] at h
  cases ha : A.spec bs with
  | none =>
    exact hA.rej bs o cs ha (fun d hd => hframe d (by simp [usesOr, hd]))
  | some u =>
    simp only [ha] at h
    cases hb : B.spec u.2 with
    | none =>
      have hrunA := hA.run u.1 bs u.2 o cs ha
        (fun d hd => hframe d (by simp [usesOr, hd]))
      rw [hAB] at hrunA
      obtain ⟨j, bs', o', cs', hj, hrun⟩ := hB.rej u.2 ((A.enc u.1).reverse ++ o) cs hb
        (fun d hd => hframe d (by simp [usesOr, hd]))
      refine ⟨A.cost u.1 + j, bs', o', cs', ?_, RunsTo.trans hrunA hrun⟩
      have hlen : bs.length = (A.enc u.1).length + u.2.length := by
        rw [hA.sound u.1 bs u.2 ha, List.length_append]
      have hc := hA.cost_le u.1
      omega
    | some v => simp [hb] at h

end Prod

/-! ## The tagged branch -/

section Tag

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α β : Type} {T1 T2 : Λ}

theorem tag_sound (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B) :
    ∀ (x : α ⊕ β) (bs rest : List Bool), tagSpec A.spec B.spec bs = some (x, rest) →
      bs = encTag A.enc B.enc x ++ rest := by
  intro x bs rest h
  match bs with
  | [] => simp [tagSpec] at h
  | [b] => cases b <;> simp [tagSpec] at h
  | false :: b :: bs₁ => simp [tagSpec] at h
  | true :: false :: bs₁ =>
    simp only [tagSpec] at h
    cases ha : A.spec bs₁ with
    | none => simp [ha] at h
    | some u =>
      simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encTag, List.cons_append, List.nil_append]
      rw [hA.sound u.1 bs₁ u.2 ha]
  | true :: true :: bs₁ =>
    simp only [tagSpec] at h
    cases hb : B.spec bs₁ with
    | none => simp [hb] at h
    | some u =>
      simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encTag, List.cons_append, List.nil_append]
      rw [hB.sound u.1 bs₁ u.2 hb]

theorem tag_cost_le (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B) :
    ∀ x : α ⊕ β, costTag A.cost B.cost x ≤ 2 * (encTag A.enc B.enc x).length := by
  intro x
  cases x with
  | inl a =>
    simp only [costTag, encTag, List.length_append, List.length_cons]
    have h := hA.cost_le a
    omega
  | inr b =>
    simp only [costTag, encTag, List.length_append, List.length_cons]
    have h := hB.cost_le b
    omega

/-- **The tagged branch's run**: the tag pair costs two transitions and dispatches to the
branch the tag names; both branches leave the machine at the same exit. -/
theorem tag_run (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B) (hAB : A.exit = B.exit)
    (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecond A.entry B.entry) :
    ∀ (x : α ⊕ β) (bs rest : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      tagSpec A.spec B.spec bs = some (x, rest) →
      (∀ d, usesOr A.uses B.uses d = true → cs d = []) →
        RunsTo M (costTag A.cost B.cost x) (cfg .start T1 bs o cs)
          (cfg .start A.exit rest ((encTag A.enc B.enc x).reverse ++ o) cs) := by
  intro x bs rest o cs h hframe
  match bs with
  | [] => simp [tagSpec] at h
  | [b] => cases b <;> simp [tagSpec] at h
  | false :: b :: bs₁ => simp [tagSpec] at h
  | true :: false :: bs₁ =>
    simp only [tagSpec] at h
    cases ha : A.spec bs₁ with
    | none => simp [ha] at h
    | some u =>
      simp only [ha, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encTag, costTag, List.cons_append, List.nil_append, List.reverse_cons]
      have hstep : RunsTo M (1 + 1)
          (cfg .start T1 (true :: false :: bs₁) o cs)
          (cfg .start A.entry bs₁ (false :: true :: o) cs) :=
        RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (false :: bs₁) o cs))
          (RunsTo.one (step_tagSecond_left T2 A.entry B.entry h2 bs₁ (true :: o) cs))
      have hA := hA.run u.1 bs₁ u.2 (false :: true :: o) cs ha
        (fun d hd => hframe d (by simp [usesOr, hd]))
      have h3 := RunsTo.trans hstep hA
      have hc : 1 + 1 + A.cost u.1 = 2 + A.cost u.1 := by omega
      rw [hc] at h3
      simpa using h3
  | true :: true :: bs₁ =>
    simp only [tagSpec] at h
    cases hb : B.spec bs₁ with
    | none => simp [hb] at h
    | some u =>
      simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      simp only [encTag, costTag, List.cons_append, List.nil_append, List.reverse_cons]
      have hstep : RunsTo M (1 + 1)
          (cfg .start T1 (true :: true :: bs₁) o cs)
          (cfg .start B.entry bs₁ (true :: true :: o) cs) :=
        RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (true :: bs₁) o cs))
          (RunsTo.one (step_tagSecond_right T2 A.entry B.entry h2 bs₁ (true :: o) cs))
      have hB := hB.run u.1 bs₁ u.2 (true :: true :: o) cs hb
        (fun d hd => hframe d (by simp [usesOr, hd]))
      have h3 := RunsTo.trans hstep hB
      have hc : 1 + 1 + B.cost u.1 = 2 + B.cost u.1 := by omega
      rw [hc, ← hAB] at h3
      simpa using h3

/-- **The tagged branch's rejection**: a missing or malformed tag pair, or a failing
branch. -/
theorem tag_rej (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B) (_hAB : A.exit = B.exit)
    (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecond A.entry B.entry) :
    ∀ (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      tagSpec A.spec B.spec bs = none →
      (∀ d, usesOr A.uses B.uses d = true → cs d = []) →
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ 2 * bs.length + 2 ∧
            RunsTo M j (cfg .start T1 bs o cs) (hlt .reject bs' o' cs') := by
  intro bs o cs h hframe
  match bs with
  | [] => exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil T1 T2 h1 .start o cs)⟩
  | [b] =>
    exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
      (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start b [] o cs))
      (RunsTo.one (step_tagSecond_nil T2 A.entry B.entry h2 b (b :: o) cs))⟩
  | false :: b :: bs₁ =>
    exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
      (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start false (b :: bs₁) o cs))
      (RunsTo.one (step_tagSecond_bad T2 A.entry B.entry h2 b bs₁ (false :: o) cs))⟩
  | true :: false :: bs₁ =>
    simp only [tagSpec] at h
    have ha : A.spec bs₁ = none := by
      cases ha : A.spec bs₁ with
      | none => rfl
      | some u => rw [ha] at h; exact absurd h (by simp)
    have hstep : RunsTo M (1 + 1)
        (cfg .start T1 (true :: false :: bs₁) o cs)
        (cfg .start A.entry bs₁ (false :: true :: o) cs) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (false :: bs₁) o cs))
        (RunsTo.one (step_tagSecond_left T2 A.entry B.entry h2 bs₁ (true :: o) cs))
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := hA.rej bs₁ (false :: true :: o) cs ha
      (fun d hd => hframe d (by simp [usesOr, hd]))
    refine ⟨1 + 1 + j, bs', o', cs', ?_, RunsTo.trans hstep hrun⟩
    simp only [List.length_cons]
    omega
  | true :: true :: bs₁ =>
    simp only [tagSpec] at h
    have hb : B.spec bs₁ = none := by
      cases hb : B.spec bs₁ with
      | none => rfl
      | some u => rw [hb] at h; exact absurd h (by simp)
    have hstep : RunsTo M (1 + 1)
        (cfg .start T1 (true :: true :: bs₁) o cs)
        (cfg .start B.entry bs₁ (true :: true :: o) cs) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (true :: bs₁) o cs))
        (RunsTo.one (step_tagSecond_right T2 A.entry B.entry h2 bs₁ (true :: o) cs))
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := hB.rej bs₁ (true :: true :: o) cs hb
      (fun d hd => hframe d (by simp [usesOr, hd]))
    refine ⟨1 + 1 + j, bs', o', cs', ?_, RunsTo.trans hstep hrun⟩
    simp only [List.length_cons]
    omega

end Tag

/-! ## The counted list, over an arbitrary compiled element

The centrepiece: the element is any valid field whose exit returns to the loop, and the
list's own counter must be one the element does not touch — the distinctness that replaces a
dynamic counter-frame invariant. -/

section ListC

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α : Type} {d : Ctr} {l1 l2 lp cont : Λ}

theorem list_sound (E : Field Λ α) (hV : Valid M E) :
    ∀ (as : List α) (bs rest : List Bool), decListB E.spec bs = some (as, rest) →
      bs = encListB E.enc as ++ rest := by
  intro as bs rest h
  rw [decListB] at h
  cases hn : Stage.decNatBits bs with
  | none => simp [hn] at h
  | some u =>
    simp only [hn] at h
    have hlen : as.length = u.1 := decCountB_length E.spec u.1 u.2 as rest h
    have hbs : bs = encNum u.1 ++ u.2 := specNum_sound bs u.1 u.2 hn
    have hu : u.2 = as.flatMap E.enc ++ rest :=
      decCountB_sound E.spec E.enc (fun a bs' rest' hh => hV.sound a bs' rest' hh) u.1 u.2 as
        rest h
    rw [encListB, hlen, hbs, hu, List.append_assoc]

theorem list_cost_le (E : Field Λ α) (hV : Valid M E) :
    ∀ as : List α, costListB E.cost as ≤ 2 * (encListB E.enc as).length := by
  intro as
  simp only [costListB, encListB, List.length_append, length_encNum]
  have h := elemsCost_le E.cost E.enc (fun a => hV.cost_le a) as
  omega

/-- **The loop, run to its continuation**: one counter tick consumed per element, each element
run by its own compiled field, the consumed bits reversed on the output stack, the counters
restored. -/
theorem list_loop_run (E : Field Λ α) (hV : Valid M E) (hp : M lp = loopCtr d E.entry cont)
    (hE : E.exit = lp) (hd : E.uses d = false) :
    ∀ (n : Nat) (as : List α) (bs rest : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      decCountB E.spec n bs = some (as, rest) →
      (∀ x, E.uses x = true → cs x = []) → cs d = [] →
        RunsTo M (elemsCost E.cost as)
          (cfg .start lp bs o (Function.update cs d (List.replicate n ())))
          (cfg .start lp rest ((as.flatMap E.enc).reverse ++ o) cs) := by
  intro n
  induction n with
  | zero =>
    intro as bs rest o cs h _ hd0
    rw [decCountB] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hcs : Function.update cs d (List.replicate 0 ()) = cs := ctr_eq_self cs d hd0
    rw [hcs]
    simpa [elemsCost] using RunsTo.refl M (cfg .start lp bs o cs)
  | succ n ih =>
    intro as bs rest o cs h hframe hd0
    rw [decCountB] at h
    cases hE1 : E.spec bs with
    | none => simp [hE1] at h
    | some u =>
      simp only [hE1] at h
      cases hc : decCountB E.spec n u.2 with
      | none => simp [hc] at h
      | some q =>
        simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hrep : Function.update cs d (List.replicate (n + 1) ())
            = Function.update cs d (() :: List.replicate n ()) := by
          rw [List.replicate_succ]
        have hstep : RunsTo M 1
            (cfg .start lp bs o (Function.update cs d (List.replicate (n + 1) ())))
            (cfg .start E.entry bs o (Function.update cs d (List.replicate n ()))) := by
          rw [hrep]
          have h' := step_loopCtr_cons lp E.entry cont d hp .start bs o
            (Function.update cs d (() :: List.replicate n ())) (List.replicate n ())
            (ctr_self cs d _)
          rw [ctr_idem] at h'
          exact RunsTo.one h'
        have hframe' : ∀ x, E.uses x = true →
            Function.update cs d (List.replicate n ()) x = [] := by
          intro x hx
          have hxd : x ≠ d := by
            intro hxd
            rw [hxd, hd] at hx
            exact absurd hx (by simp)
          rw [Function.update_of_ne hxd]
          exact hframe x hx
        have hrun := hV.run u.1 bs u.2 o
          (Function.update cs d (List.replicate n ())) hE1 hframe'
        rw [hE] at hrun
        have hih := ih q.1 u.2 q.2 ((E.enc u.1).reverse ++ o) cs hc hframe hd0
        have h3 := RunsTo.trans (RunsTo.trans hstep hrun) hih
        have hcost : 1 + E.cost u.1 + elemsCost E.cost q.1
            = elemsCost E.cost (u.1 :: q.1) := by
          rw [elemsCost]
          omega
        rw [hcost] at h3
        simpa [List.flatMap_cons, List.reverse_append, List.append_assoc] using h3

/-- **The list's run**: the length prefix ticks the counter, the loop runs the elements, and a
final loop step returns to the continuation — exactly `costListB` transitions. -/
theorem list_run (E : Field Λ α) (hV : Valid M E) (h1 : M l1 = pairFirst l2)
    (h2 : M l2 = numSecondCtr d l1 lp) (hp : M lp = loopCtr d E.entry cont)
    (hE : E.exit = lp) (hd : E.uses d = false) :
    ∀ (as : List α) (bs rest : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      decListB E.spec bs = some (as, rest) →
      (∀ x, usesAdd d E.uses x = true → cs x = []) →
        RunsTo M (costListB E.cost as) (cfg .start l1 bs o cs)
          (cfg .start cont rest ((encListB E.enc as).reverse ++ o) cs) := by
  intro as bs rest o cs h hframe
  have hd0 : cs d = [] := hframe d (by simp [usesAdd])
  have hframeE : ∀ x, E.uses x = true → cs x = [] :=
    fun x hx => hframe x (by simp [usesAdd, hx])
  rw [decListB] at h
  cases hn : Stage.decNatBits bs with
  | none => simp [hn] at h
  | some u =>
    simp only [hn] at h
    have hlen : as.length = u.1 := decCountB_length E.spec u.1 u.2 as rest h
    have hbs : bs = encNum u.1 ++ u.2 := specNum_sound bs u.1 u.2 hn
    have hpre : RunsTo M (2 * u.1 + 2) (cfg .start l1 bs o cs)
        (cfg .start lp u.2 ((encNum u.1).reverse ++ o)
          (Function.update cs d (List.replicate u.1 ()))) := by
      rw [hbs]
      have h' := numCtr_run (d := d) h1 h2 u.1 u.2 o cs
      rw [hd0, List.append_nil] at h'
      exact h'
    have hloop : RunsTo M (elemsCost E.cost as)
        (cfg .start lp u.2 ((encNum u.1).reverse ++ o)
          (Function.update cs d (List.replicate u.1 ())))
        (cfg .start lp rest ((as.flatMap E.enc).reverse ++ ((encNum u.1).reverse ++ o))
          cs) :=
      list_loop_run E hV hp hE hd u.1 as u.2 rest _ cs h hframeE hd0
    have hfin : RunsTo M 1
        (cfg .start lp rest ((as.flatMap E.enc).reverse ++ ((encNum u.1).reverse ++ o)) cs)
        (cfg .start cont rest ((as.flatMap E.enc).reverse ++ ((encNum u.1).reverse ++ o))
          cs) :=
      RunsTo.one (step_loopCtr_nil lp E.entry cont d hp .start rest _ cs hd0)
    have h3 := RunsTo.trans (RunsTo.trans hpre hloop) hfin
    have hcost : 2 * u.1 + 2 + elemsCost E.cost as + 1 = costListB E.cost as := by
      rw [costListB, hlen]
    rw [hcost] at h3
    have hout : (encListB E.enc as).reverse ++ o
        = (as.flatMap E.enc).reverse ++ ((encNum u.1).reverse ++ o) := by
      rw [encListB, hlen, List.reverse_append, List.append_assoc]
    rw [hout]
    exact h3

/-- **Rejection inside the loop**: the well-formed elements run to the continuation and the
failing one rejects, within a bound linear in the bits and the remaining count. -/
theorem list_loop_fail (E : Field Λ α) (hV : Valid M E) (hp : M lp = loopCtr d E.entry cont)
    (hE : E.exit = lp) (hd : E.uses d = false) :
    ∀ (n : Nat) (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      decCountB E.spec n bs = none →
      (∀ x, E.uses x = true → cs x = []) → cs d = [] →
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ 2 * bs.length + 2 + n ∧
            RunsTo M j (cfg .start lp bs o (Function.update cs d (List.replicate n ())))
              (hlt .reject bs' o' cs') := by
  intro n
  induction n with
  | zero =>
    intro bs o cs h
    rw [decCountB] at h
    exact absurd h (by simp)
  | succ n ih =>
    intro bs o cs h hframe hd0
    rw [decCountB] at h
    have hrep : Function.update cs d (List.replicate (n + 1) ())
        = Function.update cs d (() :: List.replicate n ()) := by
      rw [List.replicate_succ]
    have hstep : RunsTo M 1
        (cfg .start lp bs o (Function.update cs d (List.replicate (n + 1) ())))
        (cfg .start E.entry bs o (Function.update cs d (List.replicate n ()))) := by
      rw [hrep]
      have h' := step_loopCtr_cons lp E.entry cont d hp .start bs o
        (Function.update cs d (() :: List.replicate n ())) (List.replicate n ())
        (ctr_self cs d _)
      rw [ctr_idem] at h'
      exact RunsTo.one h'
    have hframe' : ∀ x, E.uses x = true →
        Function.update cs d (List.replicate n ()) x = [] := by
      intro x hx
      have hxd : x ≠ d := by
        intro hxd
        rw [hxd, hd] at hx
        exact absurd hx (by simp)
      rw [Function.update_of_ne hxd]
      exact hframe x hx
    cases hE1 : E.spec bs with
    | none =>
      obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
        hV.rej bs o (Function.update cs d (List.replicate n ())) hE1 hframe'
      exact ⟨1 + j, bs', o', cs', by omega, RunsTo.trans hstep hrun⟩
    | some u =>
      simp only [hE1] at h
      have hc : decCountB E.spec n u.2 = none := by
        cases hc : decCountB E.spec n u.2 with
        | none => rfl
        | some q => simp only [hc] at h; exact absurd h (by simp)
      have hrun := hV.run u.1 bs u.2 o (Function.update cs d (List.replicate n ())) hE1 hframe'
      rw [hE] at hrun
      obtain ⟨j, bs', o', cs', hj, hrej⟩ :=
        ih u.2 ((E.enc u.1).reverse ++ o) cs hc hframe hd0
      refine ⟨1 + E.cost u.1 + j, bs', o', cs', ?_,
        RunsTo.trans (RunsTo.trans hstep hrun) hrej⟩
      have hlen : bs.length = (E.enc u.1).length + u.2.length := by
        rw [hV.sound u.1 bs u.2 hE1, List.length_append]
      have hcost := hV.cost_le u.1
      omega

/-- **The list's rejection**: a malformed length prefix, or a failure inside the loop. -/
theorem list_rej (E : Field Λ α) (hV : Valid M E) (h1 : M l1 = pairFirst l2)
    (h2 : M l2 = numSecondCtr d l1 lp) (hp : M lp = loopCtr d E.entry cont)
    (hE : E.exit = lp) (hd : E.uses d = false) :
    ∀ (bs : List Bool) (o : List Bool) (cs : Ctr → List Unit),
      decListB E.spec bs = none →
      (∀ x, usesAdd d E.uses x = true → cs x = []) →
        ∃ (j : Nat) (bs' : List Bool) (o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ 2 * bs.length + 2 ∧
            RunsTo M j (cfg .start l1 bs o cs) (hlt .reject bs' o' cs') := by
  intro bs o cs h hframe
  have hd0 : cs d = [] := hframe d (by simp [usesAdd])
  have hframeE : ∀ x, E.uses x = true → cs x = [] :=
    fun x hx => hframe x (by simp [usesAdd, hx])
  rw [decListB] at h
  cases hn : Stage.decNatBits bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := numCtr_fail (d := d) h1 h2 bs.length bs le_rfl hn o cs
    exact ⟨j, bs', o', cs', by omega, hrun⟩
  | some u =>
    simp only [hn] at h
    have hbs : bs = encNum u.1 ++ u.2 := specNum_sound bs u.1 u.2 hn
    have hlen : bs.length = 2 * u.1 + 2 + u.2.length := by
      rw [hbs, List.length_append, length_encNum]
    have hpre : RunsTo M (2 * u.1 + 2) (cfg .start l1 bs o cs)
        (cfg .start lp u.2 ((encNum u.1).reverse ++ o)
          (Function.update cs d (List.replicate u.1 ()))) := by
      rw [hbs]
      have h' := numCtr_run (d := d) h1 h2 u.1 u.2 o cs
      rw [hd0, List.append_nil] at h'
      exact h'
    obtain ⟨j, bs', o', cs', hj, hrej⟩ :=
      list_loop_fail E hV hp hE hd u.1 u.2 ((encNum u.1).reverse ++ o) cs h hframeE hd0
    refine ⟨2 * u.1 + 2 + j, bs', o', cs', ?_, RunsTo.trans hpre hrej⟩
    omega

end ListC

/-! ## The combinators

Each shape's data is in [the header's](../../../Computability/Pds/Grammar/Defs.lean) `Field`
record; here are the machine-level obligations that make it valid. The label hypotheses are
`rfl` for any machine whose program is written as the schema dictates. -/

section Combinators

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α β : Type}

/-- **The unary atom is valid.** -/
theorem unaryF_valid (L1 L2 cont : Λ) (h1 : M L1 = pairFirst L2)
    (h2 : M L2 = numSecond L1 cont) : Valid M (unaryF L1 cont) where
  sound := fun a bs rest h => specNum_sound bs a rest h
  cost_le := fun m => by
    show costNum m ≤ 2 * (encNum m).length
    rw [costNum, length_encNum]
    omega
  run := fun m bs rest o cs h _ => by
    rw [specNum_sound bs m rest h]
    exact num_run h1 h2 m rest o cs
  rej := fun bs o cs h _ => by
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := num_fail h1 h2 bs.length bs le_rfl h o cs
    exact ⟨j, bs', o', cs', by omega, hrun⟩

/-- **The sequential product is valid.** -/
theorem prodF_valid (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B)
    (hAB : A.exit = B.entry) : Valid M (prodF A B) where
  sound := prod_sound A hA B hB
  cost_le := prod_cost_le A hA B hB
  run := prod_run A hA B hB hAB
  rej := prod_rej A hA B hB hAB

/-- **The tagged branch is valid.** -/
theorem tagF_valid (A : Field Λ α) (hA : Valid M A) (B : Field Λ β) (hB : Valid M B)
    (T1 T2 : Λ) (hAB : A.exit = B.exit) (h1 : M T1 = pairFirst T2)
    (h2 : M T2 = tagSecond A.entry B.entry) : Valid M (tagF A B T1) where
  sound := tag_sound A hA B hB
  cost_le := tag_cost_le A hA B hB
  run := tag_run A hA B hB hAB h1 h2
  rej := tag_rej A hA B hB hAB h1 h2

/-- **The counted list over a compiled element is valid**, provided the element returns to the
loop and does not touch the list's own counter. -/
theorem listF_valid (E : Field Λ α) (hV : Valid M E) (d : Ctr) (l1 l2 lp cont : Λ)
    (h1 : M l1 = pairFirst l2) (h2 : M l2 = numSecondCtr d l1 lp)
    (hp : M lp = loopCtr d E.entry cont) (hE : E.exit = lp) (hd : E.uses d = false) :
    Valid M (listF E d l1 cont) where
  sound := list_sound E hV
  cost_le := list_cost_le E hV
  run := list_run E hV h1 h2 hp hE hd
  rej := list_rej E hV h1 h2 hp hE hd

end Combinators

/-! ## The top level: the complete-input policy -/

section TopLevel

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {α : Type}

/-- **A complete encoding is accepted**, at exactly `cost + 1` transitions, with the whole
input reversed on the output stack and the counters empty. -/
theorem top_success (F : Field Λ α) (hV : Valid M F) (hdone : M F.exit = finishStmt) {bs : List Bool}
    {a : α} (h : F.spec bs = some (a, [])) :
    runSteps M (F.cost a + 1) (cfg .start F.entry bs [] noCtr)
      = some (hlt .accept [] (F.enc a).reverse noCtr) := by
  have hrun := hV.run a bs [] [] noCtr h (fun _ _ => rfl)
  rw [List.append_nil] at hrun
  exact RunsTo.trans hrun
    (RunsTo.one (step_finish_nil F.exit hdone .start (F.enc a).reverse noCtr))

/-- **Observation equivalence for a top-level machine.** It halts within `2 * |bits| + 2`
transitions on every bit string — truncated, odd and malformed alike — accepts **iff** the
bits are a complete encoding, and on a complete encoding its halted configuration and step
count are exactly the ones above. -/
theorem top_decides (F : Field Λ α) (hV : Valid M F) (hdone : M F.exit = finishStmt) (bs : List Bool) :
    ∃ (k : Nat) (c : TM2.Cfg alph Λ St), k ≤ 2 * bs.length + 2 ∧
      runSteps M k (cfg .start F.entry bs [] noCtr) = some c ∧ Halted M c ∧
      (accepts c = true ↔ langOf F bs = true) ∧
      (∀ a : α, F.spec bs = some (a, []) →
        c = hlt .accept [] (F.enc a).reverse noCtr ∧ k = F.cost a + 1) := by
  cases hs : F.spec bs with
  | none =>
    obtain ⟨j, bs', o', cs', hj, hrun⟩ := hV.rej bs [] noCtr hs (fun _ _ => rfl)
    refine ⟨j, hlt .reject bs' o' cs', hj, hrun, halted_hlt _ _ _ _, ?_, ?_⟩
    · rw [accepts_hlt, langOf, completeOf, hs]
      simp
    · intro a ha
      exact absurd ha (by simp)
  | some p =>
    match hrest : p.2 with
    | [] =>
      have hp : F.spec bs = some (p.1, []) := by rw [hs, ← hrest]
      have hsucc := top_success F hV hdone hp
      refine ⟨F.cost p.1 + 1, hlt .accept [] (F.enc p.1).reverse noCtr, ?_, hsucc,
        halted_hlt _ _ _ _, ?_, ?_⟩
      · have hb : bs = F.enc p.1 := by
          have := hV.sound p.1 bs [] hp
          simpa using this
        have hc := hV.cost_le p.1
        rw [hb]
        omega
      · rw [accepts_hlt, langOf, completeOf, hp]
        simp
      · intro a ha
        obtain rfl : p = (a, []) := by simpa using ha
        exact ⟨rfl, rfl⟩
    | b :: rest =>
      have hp : F.spec bs = some (p.1, b :: rest) := by rw [hs, ← hrest]
      have hrun := hV.run p.1 bs (b :: rest) [] noCtr hp (fun _ _ => rfl)
      rw [List.append_nil] at hrun
      have hfin := RunsTo.trans hrun
        (RunsTo.one (step_finish_cons F.exit hdone .start b rest (F.enc p.1).reverse noCtr))
      refine ⟨F.cost p.1 + 1, hlt .reject rest (F.enc p.1).reverse noCtr, ?_, hfin,
        halted_hlt _ _ _ _, ?_, ?_⟩
      · have hb : bs.length = (F.enc p.1).length + (b :: rest).length := by
          rw [hV.sound p.1 bs (b :: rest) hp, List.length_append]
        have hc := hV.cost_le p.1
        simp only [List.length_cons] at hb
        omega
      · rw [accepts_hlt, langOf, completeOf, hp]
        simp
      · intro a ha
        obtain rfl : p = (a, []) := by simpa using ha
        exact absurd hrest (by simp)

end TopLevel

/-! ## The rule machine, compiled from its shape

Each validity proof is the combinator applied to its element's, with every label hypothesis
`rfl`: the proof follows the shape exactly as the program does. -/

theorem fLoc_valid : Valid ruleProgram fLoc := unaryF_valid RLbl.loc1 .loc2 .pl1 rfl rfl

theorem fPu_valid : Valid ruleProgram fPu := unaryF_valid RLbl.pu1 .pu2 .ploop rfl rfl

theorem fPush_valid : Valid ruleProgram fPush :=
  listF_valid fPu fPu_valid Ctr.c1 RLbl.pl1 RLbl.pl2 RLbl.ploop RLbl.tloop rfl rfl rfl rfl rfl

theorem fTarget_valid : Valid ruleProgram fTarget :=
  prodF_valid fLoc fLoc_valid fPush fPush_valid rfl

/-- **A counted list over a composed element is valid**: the rule's target list, whose
element is the compiled target — itself a product containing a list on another counter. -/
theorem fTargets_valid : Valid ruleProgram fTargets :=
  listF_valid fTarget fTarget_valid Ctr.c0 RLbl.tl1 RLbl.tl2 RLbl.tloop RLbl.done rfl rfl rfl rfl rfl

theorem fSrc_valid : Valid ruleProgram fSrc := unaryF_valid RLbl.src1 .src2 .pop1 rfl rfl

theorem fPop_valid : Valid ruleProgram fPop := unaryF_valid RLbl.pop1 .pop2 .tl1 rfl rfl

/-- **The rule production is valid.** -/
theorem fRule_valid : Valid ruleProgram fRule :=
  prodF_valid fSrc fSrc_valid (prodF fPop fTargets)
    (prodF_valid fPop fPop_valid fTargets fTargets_valid rfl) rfl

theorem fRule_spec : fRule.spec = specRule := rfl

theorem fRule_enc : fRule.enc = encRuleB := rfl

theorem fRule_cost : fRule.cost = costRuleB := rfl

theorem fRule_entry : fRule.entry = RLbl.src1 := rfl

theorem fRule_exit : fRule.exit = RLbl.done := rfl

theorem fRule_lang (bs : List Bool) : langOf fRule bs = ruleLang bs := rfl

/-- **The rule machine decides complete rule encodings**, within `2 * |bits| + 2`
transitions. -/
theorem ruleReader_decides (bs : List Bool) :
    ∃ (k : Nat) (c : TM2.Cfg alph RLbl St), k ≤ 2 * bs.length + 2 ∧
      runSteps ruleProgram k (cfg .start RLbl.src1 bs [] noCtr) = some c ∧
      Halted ruleProgram c ∧
      (accepts c = true ↔ ruleLang bs = true) ∧
      (∀ r : Nat × (Nat × List (Nat × List Nat)), specRule bs = some (r, []) →
        c = hlt .accept [] (encRuleB r).reverse noCtr ∧ k = costRuleB r + 1) := by
  have h := top_decides fRule fRule_valid rfl bs
  simp only [fRule_entry, fRule_spec, fRule_enc, fRule_cost, fRule_lang] at h
  exact h

/-- The accepting run, with its exact count and output. -/
theorem ruleReader_success {bs : List Bool} {r : Nat × (Nat × List (Nat × List Nat))}
    (h : specRule bs = some (r, [])) :
    runSteps ruleProgram (costRuleB r + 1) (cfg .start RLbl.src1 bs [] noCtr)
      = some (hlt .accept [] (encRuleB r).reverse noCtr) := by
  have h2 := top_success fRule fRule_valid rfl (a := r) (by rw [fRule_spec]; exact h)
  simp only [fRule_entry, fRule_enc, fRule_cost] at h2
  exact h2

/-! ## The state machine, compiled from its shape -/

theorem fNum_valid : Valid stateProgram fNum := unaryF_valid SLbl.n1 SLbl.n2 SLbl.done rfl rfl

/-- **The tagged state production is valid**, with both branches the same compiled number. -/
theorem fState_valid : Valid stateProgram fState :=
  tagF_valid fNum fNum_valid fNum fNum_valid SLbl.t1 SLbl.t2 rfl rfl rfl

theorem fState_spec : fState.spec = specState := rfl

theorem fState_enc : fState.enc = encStateB := rfl

theorem fState_cost : fState.cost = costStateB := rfl

theorem fState_entry : fState.entry = SLbl.t1 := rfl

theorem fState_lang (bs : List Bool) : langOf fState bs = stateLang bs := rfl

/-- **The state machine decides complete state encodings**, within `2 * |bits| + 2`
transitions. -/
theorem stateReader_decides (bs : List Bool) :
    ∃ (k : Nat) (c : TM2.Cfg alph SLbl St), k ≤ 2 * bs.length + 2 ∧
      runSteps stateProgram k (cfg .start SLbl.t1 bs [] noCtr) = some c ∧
      Halted stateProgram c ∧
      (accepts c = true ↔ stateLang bs = true) ∧
      (∀ x : Nat ⊕ Nat, specState bs = some (x, []) →
        c = hlt .accept [] (encStateB x).reverse noCtr ∧ k = costStateB x + 1) := by
  have h := top_decides fState fState_valid rfl bs
  simp only [fState_entry, fState_spec, fState_enc, fState_cost, fState_lang] at h
  exact h

/-! ## The specifications are the grammar's own decoders

Through the two-bits-per-token coding, each compiled shape's specification computes what
[the encoded grammar's](../../../Computability/Pds/Encode/Defs.lean) decoder computes. -/

theorem tokensBits_nil_iff (ts : List Tok) : tokensBits ts = [] ↔ ts = [] := by
  constructor
  · intro h
    have hl : (tokensBits ts).length = 2 * ts.length := Machine.length_tokensBits ts
    rw [h] at hl
    simp only [List.length_nil] at hl
    exact List.length_eq_zero_iff.1 (by omega)
  · intro h
    rw [h]
    rfl

theorem specNum_tokensBits (ts : List Tok) :
    specNum (tokensBits ts) = (Encode.decNat ts).map fun p => (p.1, tokensBits p.2) :=
  Stage.decNatBits_tokensBits ts

theorem decCountB_tokensBits {α β : Type} (S : List Bool → Option (α × List Bool))
    (D : List Tok → Option (β × List Tok)) (f : β → α)
    (hSD : ∀ ts, S (tokensBits ts) = (D ts).map fun p => (f p.1, tokensBits p.2)) :
    ∀ (n : Nat) (ts : List Tok),
      decCountB S n (tokensBits ts)
        = (Encode.decCount D n ts).map fun p => (p.1.map f, tokensBits p.2) := by
  intro n
  induction n with
  | zero => intro ts; rfl
  | succ n ih =>
    intro ts
    rw [decCountB, Encode.decCount, hSD ts]
    cases hd : D ts with
    | none => simp
    | some p =>
      simp only [Option.map_some, ih p.2]
      cases hc : Encode.decCount D n p.2 with
      | none => simp
      | some q => simp

theorem decListB_tokensBits {α β : Type} (S : List Bool → Option (α × List Bool))
    (D : List Tok → Option (β × List Tok)) (f : β → α)
    (hSD : ∀ ts, S (tokensBits ts) = (D ts).map fun p => (f p.1, tokensBits p.2))
    (ts : List Tok) :
    decListB S (tokensBits ts)
      = (Encode.decListWith D ts).map fun p => (p.1.map f, tokensBits p.2) := by
  rw [decListB, Encode.decListWith, Stage.decNatBits_tokensBits]
  cases hd : Encode.decNat ts with
  | none => simp
  | some p =>
    simp only [Option.map_some]
    exact decCountB_tokensBits S D f hSD p.1 p.2

/-- **The tagged state specification is `Encode.decState`.** -/
theorem specState_tokensBits (ts : List Tok) :
    specState (tokensBits ts) = (Encode.decState ts).map fun p => (p.1, tokensBits p.2) := by
  match ts with
  | [] => rfl
  | Tok.u :: ts' => rfl
  | Tok.s :: ts' => rfl
  | Tok.l :: ts' =>
    show tagSpec specNum specNum (true :: false :: tokensBits ts') = _
    rw [tagSpec, Encode.decState, specNum_tokensBits]
    cases hd : Encode.decNat ts' with
    | none => simp
    | some p => simp
  | Tok.r :: ts' =>
    show tagSpec specNum specNum (true :: true :: tokensBits ts') = _
    rw [tagSpec, Encode.decState, specNum_tokensBits]
    cases hd : Encode.decNat ts' with
    | none => simp
    | some p => simp

/-- **The target specification is `Encode.decTarget`.** -/
theorem specTarget_tokensBits (ts : List Tok) :
    specTarget (tokensBits ts)
      = (Encode.decTarget ts).map fun p => ((p.1.location, p.1.push), tokensBits p.2) := by
  rw [specTarget, prodSpec, Encode.decTarget, specNum_tokensBits]
  cases hd : Encode.decNat ts with
  | none => simp
  | some p =>
    simp only [Option.map_some, decListB_tokensBits specNum Encode.decNat id
      specNum_tokensBits p.2]
    cases hl : Encode.decListWith Encode.decNat p.2 with
    | none => simp
    | some q => simp

/-- **The rule specification is `Encode.decRule`.** The target list's elements correspond
through the generic list lemma, so the counted list over a composed element is tied to the
grammar's own `decListWith decTarget`. -/
theorem specRule_tokensBits (ts : List Tok) :
    specRule (tokensBits ts)
      = (Encode.decRule ts).map fun p =>
          ((p.1.source, (p.1.pop, p.1.targets.map fun t => (t.location, t.push))),
            tokensBits p.2) := by
  rw [specRule, prodSpec, Encode.decRule, specNum_tokensBits]
  cases hd : Encode.decNat ts with
  | none => simp
  | some p =>
    simp only [Option.map_some, prodSpec, specNum_tokensBits]
    cases hd2 : Encode.decNat p.2 with
    | none => simp
    | some p2 =>
      simp only [Option.map_some, decListB_tokensBits specTarget Encode.decTarget
        (fun t => (t.location, t.push)) specTarget_tokensBits p2.2]
      cases hl : Encode.decListWith Encode.decTarget p2.2 with
      | none => simp
      | some q => simp

/-! ## The languages, against the grammar -/

/-- **The rule machine's language, on coded token strings**: exactly the complete encodings of
a rule in the sense of `Encode.decRule`. -/
theorem ruleLang_tokensBits (ts : List Tok) :
    ruleLang (tokensBits ts) = true
      ↔ ∃ r : Rule Nat Nat, Encode.decRule ts = some (r, []) := by
  rw [ruleLang, completeOf, specRule_tokensBits]
  cases hd : Encode.decRule ts with
  | none => simp
  | some p =>
    obtain ⟨r, rest⟩ := p
    simp only [Option.map_some]
    cases rest with
    | nil => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => rfl⟩
    | cons t rest' =>
      constructor
      · intro h
        cases t <;> simp [tokensBits, tokenBits] at h
      · intro hr
        obtain ⟨r', hr'⟩ := hr
        exact absurd hr' (by simp)

/-- **Every encoded rule is accepted.** -/
theorem ruleLang_encRule (r : Rule Nat Nat) : ruleLang (tokensBits (Encode.encRule r)) = true := by
  rw [ruleLang_tokensBits]
  refine ⟨r, ?_⟩
  have h := Silmaril.Proofs.Computability.Pds.Encode.decRule_encRule r []
  simpa using h

/-- **The state machine's language, on coded token strings.** -/
theorem stateLang_tokensBits (ts : List Tok) :
    stateLang (tokensBits ts) = true
      ↔ ∃ x : Nat ⊕ Nat, Encode.decState ts = some (x, []) := by
  rw [stateLang, completeOf, specState_tokensBits]
  cases hd : Encode.decState ts with
  | none => simp
  | some p =>
    obtain ⟨x, rest⟩ := p
    simp only [Option.map_some]
    cases rest with
    | nil => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
    | cons t rest' =>
      constructor
      · intro h
        cases t <;> simp [tokensBits, tokenBits] at h
      · intro hx
        obtain ⟨x', hx'⟩ := hx
        exact absurd hx' (by simp)

/-- **Every encoded state is accepted.** -/
theorem stateLang_encState (x : Nat ⊕ Nat) :
    stateLang (tokensBits (Encode.encState x)) = true := by
  rw [stateLang_tokensBits]
  refine ⟨x, ?_⟩
  have h := Silmaril.Proofs.Computability.Pds.Encode.decState_encState x []
  simpa using h

/-- **The rule machine against the grammar**: on the bits of a token string it halts within a
linear bound and accepts **iff** the tokens are a complete `Encode.decRule` encoding. -/
theorem ruleReader_tokensBits (ts : List Tok) :
    ∃ (k : Nat) (c : TM2.Cfg alph RLbl St), k ≤ 2 * (tokensBits ts).length + 2 ∧
      runSteps ruleProgram k (cfg .start RLbl.src1 (tokensBits ts) [] noCtr) = some c ∧
      Halted ruleProgram c ∧
      (accepts c = true ↔ ∃ r : Rule Nat Nat, Encode.decRule ts = some (r, [])) := by
  obtain ⟨k, c, hk, hrun, hhalt, hiff, -⟩ := ruleReader_decides (tokensBits ts)
  exact ⟨k, c, hk, hrun, hhalt, hiff.trans (ruleLang_tokensBits ts)⟩

/-! ## The `Program` initialization path

Both machines take `Bool` as their input alphabet, so the configuration `Turing.initList`
builds is the compiled field's entry configuration, with every work stack empty. -/

theorem ruleReader_initList (bs : List Bool) :
    Turing.initList ruleReader bs = cfg .start RLbl.src1 bs [] noCtr := by
  have h : Turing.initList ruleReader bs
      = TM2.Cfg.mk (some RLbl.src1) St.start (Turing.initList ruleReader bs).stk := rfl
  rw [h]
  show TM2.Cfg.mk (some RLbl.src1) St.start ((Turing.initList ruleReader bs).stk)
    = TM2.Cfg.mk (some RLbl.src1) St.start (stks bs [] noCtr)
  refine congrArg (TM2.Cfg.mk (some RLbl.src1) St.start) ?_
  funext k
  cases k with
  | inp => rfl
  | out => simp [Turing.initList, ruleReader, stks]
  | ctr d => simp [Turing.initList, ruleReader, stks, noCtr]

theorem stateReader_initList (bs : List Bool) :
    Turing.initList stateReader bs = cfg .start SLbl.t1 bs [] noCtr := by
  have h : Turing.initList stateReader bs
      = TM2.Cfg.mk (some SLbl.t1) St.start (Turing.initList stateReader bs).stk := rfl
  rw [h]
  show TM2.Cfg.mk (some SLbl.t1) St.start ((Turing.initList stateReader bs).stk)
    = TM2.Cfg.mk (some SLbl.t1) St.start (stks bs [] noCtr)
  refine congrArg (TM2.Cfg.mk (some SLbl.t1) St.start) ?_
  funext k
  cases k with
  | inp => rfl
  | out => simp [Turing.initList, stateReader, stks]
  | ctr d => simp [Turing.initList, stateReader, stks, noCtr]

/-! ## The query machine's fields are valid

One lemma per shape-at-a-site, then one application per field of the grammar. Every label
hypothesis is `rfl` and every counter side condition is `decide`. -/

section AnyReader

variable {M : QLbl → TM2.Stmt alph QLbl St}

theorem fNumAt_valid (hM : ReadsQuery M) (i : NumSite) : Valid M (fNumAt i) :=
  unaryF_valid (QLbl.num i .p1) (QLbl.num i .p2) (numCont i)
    (by rw [hM (QLbl.num i .p1) rfl]; rfl) (by rw [hM (QLbl.num i .p2) rfl]; rfl)

theorem fStateAt_valid (hM : ReadsQuery M) (tg : TagSite) (i : NumSite)
    (h : tagBranch tg = QLbl.num i .p1) : Valid M (fStateAt tg i) := by
  refine tagF_valid (fNumAt i) (fNumAt_valid hM i) (fNumAt i) (fNumAt_valid hM i)
    (QLbl.tag tg .p1) (QLbl.tag tg .p2) rfl (by rw [hM (QLbl.tag tg .p1) rfl]; rfl) ?_
  rw [hM (QLbl.tag tg .p2) rfl]
  show tagSecond (tagBranch tg) (tagBranch tg)
    = tagSecond (fNumAt i).entry (fNumAt i).entry
  rw [h]
  rfl

theorem fListAt_valid {α : Type} (hM : ReadsQuery M) (i : ListSite) (E : Field QLbl α)
    (hV : Valid M E) (helem : lstElem i = E.entry)
    (hexit : E.exit = QLbl.lst i .loop) (hd : E.uses (lstCtr i) = false) :
    Valid M (fListAt i E) := by
  refine listF_valid E hV (lstCtr i) (QLbl.lst i .l1) (QLbl.lst i .l2) (QLbl.lst i .loop)
    (lstCont i) (by rw [hM (QLbl.lst i .l1) rfl]; rfl) (by rw [hM (QLbl.lst i .l2) rfl]; rfl)
    ?_ hexit hd
  rw [hM (QLbl.lst i .loop) rfl]
  show loopCtr (lstCtr i) (lstElem i) (lstCont i)
    = loopCtr (lstCtr i) E.entry (lstCont i)
  rw [helem]

theorem fQStates_valid (hM : ReadsQuery M) : Valid M fQStates :=
  fListAt_valid hM .states _ (fStateAt_valid hM .st .sn rfl) rfl rfl (by decide)

theorem fQLetters_valid (hM : ReadsQuery M) : Valid M fQLetters :=
  fListAt_valid hM .letters _ (fNumAt_valid hM .le) rfl rfl (by decide)

theorem fQTarget_valid (hM : ReadsQuery M) : Valid M fQTarget :=
  prodF_valid (fNumAt .lc) (fNumAt_valid hM .lc) _
    (fListAt_valid hM .push _ (fNumAt_valid hM .pu) rfl rfl (by decide)) rfl

/-- **The rule's target list**: a counted list whose element is a product that itself contains
a list, on the next counter down. -/
theorem fQTargets_valid (hM : ReadsQuery M) : Valid M fQTargets :=
  fListAt_valid hM .targets _ (fQTarget_valid hM) rfl rfl (by decide)

theorem fQRule_valid (hM : ReadsQuery M) : Valid M fQRule :=
  prodF_valid (fNumAt .rs) (fNumAt_valid hM .rs) _
    (prodF_valid (fNumAt .rp) (fNumAt_valid hM .rp) _ (fQTargets_valid hM) rfl) rfl

theorem fQRules_valid (hM : ReadsQuery M) : Valid M fQRules :=
  fListAt_valid hM .rules _ (fQRule_valid hM) rfl rfl (by decide)

theorem fQEdgeTargets_valid (hM : ReadsQuery M) : Valid M fQEdgeTargets :=
  fListAt_valid hM .etargets _ (fStateAt_valid hM .ets .etn rfl) rfl rfl (by decide)

theorem fQEdge_valid (hM : ReadsQuery M) : Valid M fQEdge :=
  prodF_valid (fStateAt .es .en) (fStateAt_valid hM .es .en rfl) _
    (prodF_valid (fNumAt .ew) (fNumAt_valid hM .ew) _ (fQEdgeTargets_valid hM) rfl) rfl

theorem fQEdges_valid (hM : ReadsQuery M) : Valid M fQEdges :=
  fListAt_valid hM .edges _ (fQEdge_valid hM) rfl rfl (by decide)

theorem fQFinal_valid (hM : ReadsQuery M) : Valid M fQFinal :=
  fListAt_valid hM .final _ (fStateAt_valid hM .fs .fn rfl) rfl rfl (by decide)

theorem fQState_valid (hM : ReadsQuery M) : Valid M fQState :=
  fStateAt_valid hM .qs .qn rfl

theorem fQStack_valid (hM : ReadsQuery M) : Valid M fQStack :=
  fListAt_valid hM .stack _ (fNumAt_valid hM .ku) rfl rfl (by decide)

/-- **The whole query production is valid for any machine that reads the query** — the finish
is the only label it may differ at. -/
theorem fQuery_valid_of (hM : ReadsQuery M) : Valid M fQuery :=
  prodF_valid fQStates (fQStates_valid hM) _
    (prodF_valid fQLetters (fQLetters_valid hM) _
      (prodF_valid fQRules (fQRules_valid hM) _
        (prodF_valid fQEdges (fQEdges_valid hM) _
          (prodF_valid fQFinal (fQFinal_valid hM) _
            (prodF_valid fQState (fQState_valid hM) _ (fQStack_valid hM) rfl) rfl) rfl) rfl)
        rfl) rfl

end AnyReader

theorem readsQuery_self : ReadsQuery queryProgram := fun _ _ => rfl

/-- **The query production is valid for the query machine.** -/
theorem fQuery_valid : Valid queryProgram fQuery := fQuery_valid_of readsQuery_self

theorem fQuery_entry : fQuery.entry = QLbl.lst ListSite.states LPos.l1 := rfl

theorem fQuery_exit : fQuery.exit = QLbl.done := rfl

theorem fQuery_lang (bs : List Bool) : langOf fQuery bs = queryLang bs := rfl

/-! ## The correspondences compose like the shape

`Agree S D` says a bit-level specification computes what a token-level decoder computes,
through the coding. One lemma per shape, and then the query's correspondence is its shape
spelled out. -/

theorem agree_num : Agree specNum Encode.decNat := specNum_tokensBits

theorem agree_state : Agree specState Encode.decState := specState_tokensBits

theorem agree_prod {α β : Type} {SA : List Bool → Option (α × List Bool)}
    {DA : List Tok → Option (α × List Tok)} {SB : List Bool → Option (β × List Bool)}
    {DB : List Tok → Option (β × List Tok)} (hA : Agree SA DA) (hB : Agree SB DB) :
    Agree (prodSpec SA SB) (prodD DA DB) := by
  intro ts
  rw [prodSpec, prodD, hA ts]
  cases hda : DA ts with
  | none => simp
  | some u =>
    simp only [Option.map_some, hB u.2]
    cases hdb : DB u.2 with
    | none => simp
    | some v => simp

theorem agree_list {α : Type} {S : List Bool → Option (α × List Bool)}
    {D : List Tok → Option (α × List Tok)} (h : Agree S D) :
    Agree (decListB S) (Encode.decListWith D) := by
  intro ts
  have h2 := decListB_tokensBits S D id h ts
  simpa using h2

theorem agree_target : Agree fQTarget.spec decTargetD :=
  agree_prod agree_num (agree_list agree_num)

theorem agree_rule : Agree fQRule.spec decRuleD :=
  agree_prod agree_num (agree_prod agree_num (agree_list agree_target))

theorem agree_edge : Agree fQEdge.spec decEdgeD :=
  agree_prod agree_state (agree_prod agree_num (agree_list agree_state))

/-- **The query specification agrees with the seven-fold token-level product.** -/
theorem agree_query : Agree specQuery decQueryD :=
  agree_prod (agree_list agree_state)
    (agree_prod (agree_list agree_num)
      (agree_prod (agree_list agree_rule)
        (agree_prod (agree_list agree_edge)
          (agree_prod (agree_list agree_state)
            (agree_prod agree_state (agree_list agree_num))))))

/-! ## The token-level product is the grammar's own decoder

`Encode.decQuery` is written out by hand; these lemmas identify it with the seven-fold product
of `Encode`'s own component decoders, under the tuple-to-structure translations. -/

theorem decCount_map {α β : Type} (D : List Tok → Option (α × List Tok))
    (D' : List Tok → Option (β × List Tok)) (g : β → α)
    (h : ∀ ts, D ts = (D' ts).map fun p => (g p.1, p.2)) :
    ∀ (n : Nat) (ts : List Tok),
      Encode.decCount D n ts = (Encode.decCount D' n ts).map fun p => (p.1.map g, p.2) := by
  intro n
  induction n with
  | zero => intro ts; rfl
  | succ n ih =>
    intro ts
    rw [Encode.decCount, Encode.decCount, h ts]
    cases hd : D' ts with
    | none => simp
    | some u =>
      simp only [Option.map_some, ih u.2]
      cases hc : Encode.decCount D' n u.2 with
      | none => simp
      | some v => simp

theorem decListWith_map {α β : Type} (D : List Tok → Option (α × List Tok))
    (D' : List Tok → Option (β × List Tok)) (g : β → α)
    (h : ∀ ts, D ts = (D' ts).map fun p => (g p.1, p.2)) (ts : List Tok) :
    Encode.decListWith D ts
      = (Encode.decListWith D' ts).map fun p => (p.1.map g, p.2) := by
  rw [Encode.decListWith, Encode.decListWith]
  cases hn : Encode.decNat ts with
  | none => simp
  | some u => exact decCount_map D D' g h u.1 u.2

theorem decTarget_D (ts : List Tok) :
    Encode.decTarget ts = (decTargetD ts).map fun p => (toTarget p.1, p.2) := by
  rw [Encode.decTarget, decTargetD, prodD]
  cases hn : Encode.decNat ts with
  | none => simp 
  | some u =>
    simp only 
    cases hl : Encode.decListWith Encode.decNat u.2 with
    | none => simp 
    | some v => simp [toTarget]

theorem decRule_D (ts : List Tok) :
    Encode.decRule ts = (decRuleD ts).map fun p => (toRule p.1, p.2) := by
  rw [Encode.decRule, decRuleD, prodD]
  cases hn : Encode.decNat ts with
  | none => simp 
  | some u =>
    simp only [prodD]
    cases hn2 : Encode.decNat u.2 with
    | none => simp 
    | some u2 =>
      simp only [decListWith_map Encode.decTarget decTargetD toTarget decTarget_D]
      cases hl : Encode.decListWith decTargetD u2.2 with
      | none => simp 
      | some v => simp [toRule]

theorem decEdge_D (ts : List Tok) :
    Encode.decEdge ts = (decEdgeD ts).map fun p => (toEdge p.1, p.2) := by
  rw [Encode.decEdge, decEdgeD, prodD]
  cases hn : Encode.decState ts with
  | none => simp 
  | some u =>
    simp only [prodD]
    cases hn2 : Encode.decNat u.2 with
    | none => simp 
    | some u2 =>
      simp only 
      cases hl : Encode.decListWith Encode.decState u2.2 with
      | none => simp 
      | some v => simp [toEdge]

/-- **`Encode.decQuery` is the seven-fold product plus the end-of-input check.** -/
theorem decQuery_D (ts : List Tok) :
    Encode.decQuery ts
      = match decQueryD ts with
        | some (t, []) => some (toQuery t)
        | _ => none := by
  rw [Encode.decQuery, decQueryD, prodD]
  cases h1 : Encode.decListWith Encode.decState ts with
  | none => simp 
  | some u1 =>
    simp only [prodD]
    cases h2 : Encode.decListWith Encode.decNat u1.2 with
    | none => simp 
    | some u2 =>
      simp only [decListWith_map Encode.decRule decRuleD toRule decRule_D]
      cases h3 : Encode.decListWith decRuleD u2.2 with
      | none => simp 
      | some u3 =>
        simp only [Option.map_some,
          decListWith_map Encode.decEdge decEdgeD toEdge decEdge_D]
        cases h4 : Encode.decListWith decEdgeD u3.2 with
        | none => simp 
        | some u4 =>
          simp only [Option.map_some]
          cases h5 : Encode.decListWith Encode.decState u4.2 with
          | none => simp 
          | some u5 =>
            simp only 
            cases h6 : Encode.decState u5.2 with
            | none => simp 
            | some u6 =>
              simp only 
              cases h7 : Encode.decListWith Encode.decNat u6.2 with
              | none => simp 
              | some u7 =>
                simp only 
                match hrest : u7.2 with
                | [] => simp [toQuery]
                | t :: rest => simp 

/-! ## The query machine -/

theorem fQuery_spec : fQuery.spec = specQuery := rfl

theorem fQuery_enc : fQuery.enc = encQueryB := rfl

theorem fQuery_cost : fQuery.cost = costQueryB := rfl

/-- **The machine's language on coded token strings is exactly `Encode.decQuery`'s domain.**
The complete-input finish is what makes this an iff: `decQuery` also demands that nothing is
left over. -/
theorem queryLang_tokensBits (ts : List Tok) :
    queryLang (tokensBits ts) = true ↔ (Encode.decQuery ts).isSome = true := by
  rw [queryLang, langOf, completeOf, fQuery_spec, agree_query ts, decQuery_D]
  cases hd : decQueryD ts with
  | none => simp
  | some p =>
    obtain ⟨t, rest⟩ := p
    simp only [Option.map_some]
    cases rest with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons x r =>
      constructor
      · intro h
        cases x <;> simp [tokensBits, tokenBits] at h
      · intro h
        simp at h

/-- **Exact semantic agreement with `Encode.decQuery`**: the tuple the machine's specification
reads, translated by `toQuery`, is the query `decQuery` returns — and one exists exactly when
`decQuery` succeeds. -/
theorem specQuery_decQuery (ts : List Tok) (q : Query) :
    (∃ t : QueryTuple, specQuery (tokensBits ts) = some (t, []) ∧ toQuery t = q)
      ↔ Encode.decQuery ts = some q := by
  rw [agree_query ts, decQuery_D]
  cases hd : decQueryD ts with
  | none => simp
  | some p =>
    obtain ⟨t, rest⟩ := p
    simp only [Option.map_some]
    cases rest with
    | nil =>
      have hnil : tokensBits ([] : List Tok) = [] := rfl
      constructor
      · intro ht
        obtain ⟨t', ht', htq⟩ := ht
        rw [hnil, Option.some.injEq, Prod.mk.injEq] at ht'
        rw [← ht'.1] at htq
        show some (toQuery t) = some q
        rw [htq]
      · intro h
        have h2 : some (toQuery t) = some q := h
        rw [Option.some.injEq] at h2
        exact ⟨t, by rw [hnil], h2⟩
    | cons x r =>
      constructor
      · intro ht
        obtain ⟨t', ht', -⟩ := ht
        cases x <;> simp [tokensBits, tokenBits] at ht'
      · intro h
        simp at h

/-- **The query machine decides complete query encodings**, within `2 * |bits| + 2`
transitions on every bit string — truncated, odd, malformed and trailing included. -/
theorem queryReader_decides (bs : List Bool) :
    ∃ (k : Nat) (c : TM2.Cfg alph QLbl St), k ≤ 2 * bs.length + 2 ∧
      runSteps queryProgram k (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
        = some c ∧
      Halted queryProgram c ∧
      (accepts c = true ↔ queryLang bs = true) ∧
      (∀ t : QueryTuple, specQuery bs = some (t, []) →
        c = hlt .accept [] (encQueryB t).reverse noCtr ∧ k = costQueryB t + 1) := by
  have h := top_decides fQuery fQuery_valid rfl bs
  simp only [fQuery_entry, fQuery_spec, fQuery_enc, fQuery_cost, fQuery_lang] at h
  exact h

/-- **The output interface.** On acceptance the output stack holds the **whole input,
reversed**, the input stack is empty and every counter is empty — so a validation stage
appended at the finish starts with the encoding on its work stack and nothing else. -/
theorem queryReader_output {bs : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, [])) :
    runSteps queryProgram (costQueryB t + 1)
        (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      = some (hlt .accept [] bs.reverse noCtr) := by
  have hb : bs = encQueryB t := by
    have h0 := fQuery_valid.sound t bs [] h
    rw [fQuery_enc] at h0
    simpa using h0
  have h2 := top_success fQuery fQuery_valid rfl (a := t) h
  simp only [fQuery_entry, fQuery_enc, fQuery_cost] at h2
  rw [← hb] at h2
  exact h2

/-- **Every encoded query is read**, in exactly `costQueryB t + 1` transitions, and the tuple
read denotes exactly that query. -/
theorem queryReader_encQuery (q : Query) :
    ∃ t : QueryTuple,
      specQuery (tokensBits (Encode.encQuery q)) = some (t, []) ∧ toQuery t = q ∧
        runSteps queryProgram (costQueryB t + 1)
            (cfg .start (QLbl.lst ListSite.states LPos.l1)
              (tokensBits (Encode.encQuery q)) [] noCtr)
          = some (hlt .accept [] (tokensBits (Encode.encQuery q)).reverse noCtr) := by
  obtain ⟨t, ht, htq⟩ := (specQuery_decQuery (Encode.encQuery q) q).2
    (Silmaril.Computability.Pds.Encode.decQuery_encQuery q)
  exact ⟨t, ht, htq, queryReader_output ht⟩

/-- **Every encoded query is accepted.** -/
theorem queryLang_encQuery (q : Query) :
    queryLang (tokensBits (Encode.encQuery q)) = true := by
  rw [queryLang_tokensBits, Silmaril.Computability.Pds.Encode.decQuery_encQuery]
  rfl

/-- **The query machine against the grammar**: on the bits of a token string it halts within a
linear bound and accepts **iff** `Encode.decQuery` succeeds on those tokens. -/
theorem queryReader_tokensBits (ts : List Tok) :
    ∃ (k : Nat) (c : TM2.Cfg alph QLbl St), k ≤ 2 * (tokensBits ts).length + 2 ∧
      runSteps queryProgram k
          (cfg .start (QLbl.lst ListSite.states LPos.l1) (tokensBits ts) [] noCtr) = some c ∧
      Halted queryProgram c ∧
      (accepts c = true ↔ (Encode.decQuery ts).isSome = true) := by
  obtain ⟨k, c, hk, hrun, hhalt, hiff, -⟩ := queryReader_decides (tokensBits ts)
  exact ⟨k, c, hk, hrun, hhalt, hiff.trans (queryLang_tokensBits ts)⟩

/-- **The validation hook, spelled out.** In *any* machine that reads the query, a complete
encoding runs to the finish label in exactly `costQueryB t` transitions, leaving the whole
input reversed on the output stack, the input stack empty and every counter empty. A
validation stage placed at `QLbl.done` therefore starts from exactly that configuration and
inherits the verified decoder. -/
theorem queryReader_hook {M : QLbl → TM2.Stmt alph QLbl St} (hM : ReadsQuery M)
    {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    RunsTo M (costQueryB t) (cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr)
      (cfg .start QLbl.done [] bs.reverse noCtr) := by
  have hb : bs = encQueryB t := by
    have h0 := (fQuery_valid_of hM).sound t bs [] h
    rw [fQuery_enc] at h0
    simpa using h0
  have hrun := (fQuery_valid_of hM).run t bs [] [] noCtr h (fun _ _ => rfl)
  simp only [fQuery_entry, fQuery_exit, fQuery_enc, fQuery_cost, List.append_nil] at hrun
  rw [← hb] at hrun
  exact hrun

theorem queryReader_initList (bs : List Bool) :
    Turing.initList queryReader bs
      = cfg .start (QLbl.lst ListSite.states LPos.l1) bs [] noCtr := by
  have h : Turing.initList queryReader bs
      = TM2.Cfg.mk (some (QLbl.lst ListSite.states LPos.l1)) St.start
        (Turing.initList queryReader bs).stk := rfl
  rw [h]
  show TM2.Cfg.mk (some (QLbl.lst ListSite.states LPos.l1)) St.start
      ((Turing.initList queryReader bs).stk)
    = TM2.Cfg.mk (some (QLbl.lst ListSite.states LPos.l1)) St.start (stks bs [] noCtr)
  refine congrArg (TM2.Cfg.mk (some (QLbl.lst ListSite.states LPos.l1)) St.start) ?_
  funext k
  cases k with
  | inp => rfl
  | out => simp [Turing.initList, queryReader, stks]
  | ctr d => simp [Turing.initList, queryReader, stks, noCtr]

end Silmaril.Proofs.Computability.Pds.Grammar
