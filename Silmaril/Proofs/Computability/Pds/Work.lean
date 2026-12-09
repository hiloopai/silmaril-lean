module

public import Silmaril.Computability.Pds.Work.Defs
public import Silmaril.Proofs.Computability.Pds.Grammar

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Work

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Proofs.Computability.Pds.Grammar
open Turing

/-! ## The work-stack transitions

Each builder's transitions, proved once against a hypothesis of the form
`M L = copyStmt src dst L cont`, for an arbitrary machine over the grammar's stacks. -/

section Steps

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

theorem step_copy_cons (L : Λ) (src dst : Ctr) (again cont : Λ)
    (hL : M L = copyStmt src dst again cont) (hne : dst ≠ src) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (t : List Unit) (h : cs src = () :: t) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start again bs o
          (Function.update (Function.update cs src t) dst (() :: cs dst))) := by
  have hcs : stks bs o cs (Stk.ctr src) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, copyStmt]
  have hdst : stks bs o (Function.update cs src t) (Stk.ctr dst) = cs dst :=
    Function.update_of_ne hne _ _
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr, hdst, upd_ctr]
  rfl

theorem step_copy_nil (L : Λ) (src dst : Ctr) (again cont : Λ)
    (hL : M L = copyStmt src dst again cont) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (h : cs src = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start cont bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr src) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, copyStmt]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs src h]
  rfl

theorem step_dup_cons (L : Λ) (src d₁ d₂ : Ctr) (again cont : Λ)
    (hL : M L = dupStmt src d₁ d₂ again cont) (h1 : d₁ ≠ src) (h2 : d₂ ≠ src)
    (h12 : d₂ ≠ d₁) (s : St) (bs o : List Bool) (cs : Ctr → List Unit) (t : List Unit)
    (h : cs src = () :: t) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start again bs o
          (Function.update (Function.update (Function.update cs src t) d₁ (() :: cs d₁)) d₂
            (() :: cs d₂))) := by
  have hcs : stks bs o cs (Stk.ctr src) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, dupStmt]
  have h1' : stks bs o (Function.update cs src t) (Stk.ctr d₁) = cs d₁ :=
    Function.update_of_ne h1 _ _
  have h2' : stks bs o (Function.update (Function.update cs src t) d₁ (() :: cs d₁))
      (Stk.ctr d₂) = cs d₂ := by
    show Function.update (Function.update cs src t) d₁ (() :: cs d₁) d₂ = cs d₂
    rw [Function.update_of_ne h12, Function.update_of_ne h2]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr, h1', upd_ctr, h2', upd_ctr]
  rfl

theorem step_dup_nil (L : Λ) (src d₁ d₂ : Ctr) (again cont : Λ)
    (hL : M L = dupStmt src d₁ d₂ again cont) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (h : cs src = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start cont bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr src) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, dupStmt]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs src h]
  rfl

theorem step_clear_cons (L : Λ) (d : Ctr) (again cont : Λ)
    (hL : M L = clearStmt d again cont) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (t : List Unit) (h : cs d = () :: t) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start again bs o (Function.update cs d t)) := by
  have hcs : stks bs o cs (Stk.ctr d) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, clearStmt]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_clear_nil (L : Λ) (d : Ctr) (again cont : Λ)
    (hL : M L = clearStmt d again cont) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (h : cs d = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start cont bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr d) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, clearStmt]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs d h]
  rfl

/-! ### The comparison's four transitions -/

theorem step_eq_both (L : Λ) (a b : Ctr) (again eqL neqL : Λ)
    (hL : M L = eqStmt a b again eqL neqL) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (ta tb : List Unit) (ha : cs a = () :: ta)
    (hb : Function.update cs a ta b = () :: tb) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start again bs o (Function.update (Function.update cs a ta) b tb)) := by
  have hca : stks bs o cs (Stk.ctr a) = () :: ta := ha
  have hcb : stks bs o (Function.update cs a ta) (Stk.ctr b) = () :: tb := hb
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, eqStmt]
  simp only [TM2.stepAux, hca, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  simp only [hcb, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_eq_aEmpty_bEmpty (L : Λ) (a b : Ctr) (again eqL neqL : Λ)
    (hL : M L = eqStmt a b again eqL neqL) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (ha : cs a = []) (hb : cs b = []) :
    TM2.step M (cfg s L bs o cs) = some (cfg .start eqL bs o cs) := by
  have hca : stks bs o cs (Stk.ctr a) = [] := ha
  have hcb : stks bs o cs (Stk.ctr b) = [] := hb
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, eqStmt]
  simp only [TM2.stepAux, hca, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs a ha]
  simp only [hcb, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs b hb]
  rfl

theorem step_eq_aEmpty_bCons (L : Λ) (a b : Ctr) (again eqL neqL : Λ)
    (hL : M L = eqStmt a b again eqL neqL) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (tb : List Unit) (ha : cs a = []) (hb : cs b = () :: tb) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start neqL bs o (Function.update cs b tb)) := by
  have hca : stks bs o cs (Stk.ctr a) = [] := ha
  have hcb : stks bs o cs (Stk.ctr b) = () :: tb := hb
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, eqStmt]
  simp only [TM2.stepAux, hca, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self cs a ha]
  simp only [hcb, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_eq_aCons_bEmpty (L : Λ) (a b : Ctr) (again eqL neqL : Λ)
    (hL : M L = eqStmt a b again eqL neqL) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (ta : List Unit) (ha : cs a = () :: ta)
    (hb : Function.update cs a ta b = []) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg .start neqL bs o (Function.update cs a ta)) := by
  have hca : stks bs o cs (Stk.ctr a) = () :: ta := ha
  have hcb : stks bs o (Function.update cs a ta) (Stk.ctr b) = [] := hb
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, eqStmt]
  simp only [TM2.stepAux, hca, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  simp only [hcb, List.head?_nil, List.tail_nil, beq_self_eq_true]
  rw [upd_ctr, ctr_eq_self _ b hb]
  rfl

/-! ### Restoring the input, the tallying tag, the flag and the verdict -/

theorem step_restore_cons (L : Λ) (again cont : Λ) (hL : M L = restoreStmt again cont)
    (s : St) (bs : List Bool) (b : Bool) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs (b :: o) cs) = some (cfg (.got b) again (b :: bs) o cs) := by
  show some (TM2.stepAux (M L) s (stks bs (b :: o) cs)) = _
  rw [hL, restoreStmt]
  show some (TM2.Cfg.mk (some again) (St.got b)
      (Function.update (Function.update (stks bs (b :: o) cs) Stk.out o) Stk.inp
        (b :: bs))) = _
  rw [upd_out, upd_inp]
  rfl

theorem step_restore_nil (L : Λ) (again cont : Λ) (hL : M L = restoreStmt again cont)
    (s : St) (bs : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs [] cs) = some (cfg .start cont bs [] cs) := by
  show some (TM2.stepAux (M L) s (stks bs [] cs)) = _
  rw [hL, restoreStmt]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (stks bs ([] : List Bool) cs) Stk.out [])) = _
  rw [upd_out]
  rfl

theorem step_tagTally_left (L : Λ) (d : Ctr) (left right : Λ)
    (hL : M L = tagSecondTally d left right) (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (false :: bs) o cs)
      = some (cfg .start left bs (false :: o) cs) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (false :: bs) o cs)) = _
  rw [hL, tagSecondTally]
  show some (TM2.Cfg.mk (some left) St.start
      (Function.update (Function.update (stks (false :: bs) o cs) Stk.inp bs) Stk.out
        (false :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_tagTally_right (L : Λ) (d : Ctr) (left right : Λ)
    (hL : M L = tagSecondTally d left right) (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got true) L (true :: bs) o cs)
      = some (cfg .start right bs (true :: o) (Function.update cs d (() :: cs d))) := by
  show some (TM2.stepAux (M L) (St.got true) (stks (true :: bs) o cs)) = _
  rw [hL, tagSecondTally]
  show some (TM2.Cfg.mk (some right) St.start
      (Function.update (Function.update (Function.update (stks (true :: bs) o cs) Stk.inp bs)
        Stk.out (true :: o)) (Stk.ctr d) (() :: cs d))) = _
  rw [upd_inp, upd_out, upd_ctr]
  rfl

theorem step_tagTally_nil (L : Λ) (d : Ctr) (left right : Λ)
    (hL : M L = tagSecondTally d left right) (b : Bool) (o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got b) L [] o cs) = some (hlt .reject [] o cs) := by
  show some (TM2.stepAux (M L) (St.got b) (stks [] o cs)) = _
  rw [hL, tagSecondTally]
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

theorem step_tagTally_bad (L : Λ) (d : Ctr) (left right : Λ)
    (hL : M L = tagSecondTally d left right) (b : Bool) (bs o : List Bool)
    (cs : Ctr → List Unit) :
    TM2.step M (cfg (.got false) L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) (St.got false) (stks (b :: bs) o cs)) = _
  rw [hL, tagSecondTally]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_clearInp_cons (L : Λ) (again cont : Λ) (hL : M L = clearInpStmt again cont)
    (s : St) (b : Bool) (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L (b :: bs) o cs) = some (cfg .start again bs o cs) := by
  show some (TM2.stepAux (M L) s (stks (b :: bs) o cs)) = _
  rw [hL, clearInpStmt]
  show some (TM2.Cfg.mk (some again) St.start
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_clearInp_nil (L : Λ) (again cont : Λ) (hL : M L = clearInpStmt again cont)
    (s : St) (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L [] o cs) = some (cfg .start cont [] o cs) := by
  show some (TM2.stepAux (M L) s (stks [] o cs)) = _
  rw [hL, clearInpStmt]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
  rw [upd_inp]
  rfl

theorem step_shift_cons (L : Λ) (again cont : Λ) (hL : M L = shiftStmt again cont) (s : St)
    (b : Bool) (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L (b :: bs) o cs) = some (cfg (.got b) again bs (b :: o) cs) := by
  show some (TM2.stepAux (M L) s (stks (b :: bs) o cs)) = _
  rw [hL, shiftStmt]
  show some (TM2.Cfg.mk (some again) (St.got b)
      (Function.update (Function.update (stks (b :: bs) o cs) Stk.inp bs) Stk.out
        (b :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_shift_nil (L : Λ) (again cont : Λ) (hL : M L = shiftStmt again cont) (s : St)
    (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L [] o cs) = some (cfg .start cont [] o cs) := by
  show some (TM2.stepAux (M L) s (stks [] o cs)) = _
  rw [hL, shiftStmt]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
  rw [upd_inp]
  rfl

theorem step_setFlag (L : Λ) (cont : Λ) (hL : M L = setFlagStmt cont) (s : St)
    (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs o cs)
      = some (cfg s cont bs o (Function.update cs .flag (() :: cs .flag))) := by
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, setFlagStmt]
  show some (TM2.Cfg.mk (some cont) s
      (Function.update (stks bs o cs) (Stk.ctr Ctr.flag) (() :: cs .flag))) = _
  rw [upd_ctr]
  rfl

theorem step_inputDone_nil (L : Λ) (cont : Λ) (hL : M L = inputDoneStmt cont) (s : St)
    (o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L [] o cs) = some (cfg .start cont [] o cs) := by
  show some (TM2.stepAux (M L) s (stks [] o cs)) = _
  rw [hL, inputDoneStmt]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (stks ([] : List Bool) o cs) Stk.inp [])) = _
  rw [upd_inp]
  rfl

theorem step_inputDone_cons (L : Λ) (cont : Λ) (hL : M L = inputDoneStmt cont) (s : St)
    (b : Bool) (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L (b :: bs) o cs) = some (hlt .reject bs o cs) := by
  show some (TM2.stepAux (M L) s (stks (b :: bs) o cs)) = _
  rw [hL, inputDoneStmt]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stks (b :: bs) o cs) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_flag_cons (L : Λ) (hL : M L = flagStmt) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (t : List Unit) (h : cs .flag = () :: t) :
    TM2.step M (cfg s L bs o cs)
      = some (hlt .accept bs o (Function.update cs .flag t)) := by
  have hcs : stks bs o cs (Stk.ctr Ctr.flag) = () :: t := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, flagStmt]
  simp only [TM2.stepAux, hcs, List.head?_cons, List.tail_cons]
  rw [upd_ctr]
  rfl

theorem step_flag_nil (L : Λ) (hL : M L = flagStmt) (s : St) (bs o : List Bool)
    (cs : Ctr → List Unit) (h : cs .flag = []) :
    TM2.step M (cfg s L bs o cs) = some (hlt .reject bs o cs) := by
  have hcs : stks bs o cs (Stk.ctr Ctr.flag) = [] := h
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL, flagStmt]
  simp only [TM2.stepAux, hcs, List.head?_nil, List.tail_nil]
  rw [upd_ctr, ctr_eq_self cs .flag h]
  rfl

end Steps

/-! ## The stages, with exact counts and frames

Each run theorem says what the stage does to the two stacks it touches and that it **leaves
every other stack alone** — the frame property the validator's composition needs. -/

section Stages

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

/-- A counter state equality, componentwise. -/
theorem ctr_ext {cs cs' : Ctr → List Unit} (h : ∀ d, cs d = cs' d) : cs = cs' := funext h

/-- Pushing onto a tally and prepending to it agree, for tallies of units. -/
theorem replicate_cons_append (n : Nat) (l : List Unit) :
    List.replicate n () ++ (() :: l) = () :: (List.replicate n () ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, ih, List.cons_append]

/-- **Copying a tally**: `n` ticks move in exactly `n + 1` transitions, the source is emptied,
and no other stack changes. -/
theorem copy_run {L cont : Λ} {src dst : Ctr} (hL : M L = copyStmt src dst L cont)
    (hne : dst ≠ src) :
    ∀ (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs src = List.replicate n () →
        RunsTo M (n + 1) (cfg s L bs o cs)
          (cfg .start cont bs o
            (Function.update (Function.update cs src []) dst
              (List.replicate n () ++ cs dst))) := by
  intro n
  induction n with
  | zero =>
    intro s bs o cs h
    have hst : Function.update (Function.update cs src []) dst
        (List.replicate 0 () ++ cs dst) = cs := by
      funext d
      simp only [Function.update_apply, List.replicate_zero, List.nil_append]
      split_ifs <;> simp_all
    rw [hst]
    exact RunsTo.one (step_copy_nil L src dst L cont hL s bs o cs h)
  | succ n ih =>
    intro s bs o cs h
    have hcons : cs src = () :: List.replicate n () := by rw [h, List.replicate_succ]
    have hstep := step_copy_cons L src dst L cont hL hne s bs o cs _ hcons
    have hsrc' : Function.update (Function.update cs src (List.replicate n ())) dst
        (() :: cs dst) src = List.replicate n () := by
      rw [Function.update_of_ne (Ne.symm hne), Function.update_self]
    have hrest := ih .start bs o _ hsrc'
    have hst : Function.update (Function.update
          (Function.update (Function.update cs src (List.replicate n ())) dst (() :: cs dst))
          src []) dst
            (List.replicate n () ++ Function.update
              (Function.update cs src (List.replicate n ())) dst (() :: cs dst) dst)
        = Function.update (Function.update cs src []) dst
            (List.replicate (n + 1) () ++ cs dst) := by
      funext d
      simp only [Function.update_apply]
      split_ifs <;> simp_all [List.replicate_succ, replicate_cons_append]
    rw [hst] at hrest
    have h2 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (n + 1) = n + 1 + 1 := by omega
    rw [hc] at h2
    exact h2

/-- **Duplicating a tally**: `n` ticks become `n` on each of two counters, in exactly `n + 1`
transitions. -/
theorem dup_run {L cont : Λ} {src d₁ d₂ : Ctr} (hL : M L = dupStmt src d₁ d₂ L cont)
    (h1 : d₁ ≠ src) (h2 : d₂ ≠ src) (h12 : d₂ ≠ d₁) :
    ∀ (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs src = List.replicate n () →
        RunsTo M (n + 1) (cfg s L bs o cs)
          (cfg .start cont bs o
            (Function.update (Function.update (Function.update cs src []) d₁
              (List.replicate n () ++ cs d₁)) d₂ (List.replicate n () ++ cs d₂))) := by
  intro n
  induction n with
  | zero =>
    intro s bs o cs h
    have hst : Function.update (Function.update (Function.update cs src []) d₁
        (List.replicate 0 () ++ cs d₁)) d₂ (List.replicate 0 () ++ cs d₂) = cs := by
      funext d
      simp only [Function.update_apply, List.replicate_zero, List.nil_append]
      split_ifs <;> simp_all
    rw [hst]
    exact RunsTo.one (step_dup_nil L src d₁ d₂ L cont hL s bs o cs h)
  | succ n ih =>
    intro s bs o cs h
    have hcons : cs src = () :: List.replicate n () := by rw [h, List.replicate_succ]
    have hstep := step_dup_cons L src d₁ d₂ L cont hL h1 h2 h12 s bs o cs _ hcons
    have hsrc' : Function.update (Function.update (Function.update cs src
        (List.replicate n ())) d₁ (() :: cs d₁)) d₂ (() :: cs d₂) src
          = List.replicate n () := by
      rw [Function.update_of_ne (Ne.symm h2), Function.update_of_ne (Ne.symm h1),
        Function.update_self]
    have hrest := ih .start bs o _ hsrc'
    have hst : Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update cs src (List.replicate n ())) d₁
            (() :: cs d₁)) d₂ (() :: cs d₂)) src []) d₁
              (List.replicate n () ++ Function.update (Function.update
                (Function.update cs src (List.replicate n ())) d₁ (() :: cs d₁)) d₂
                  (() :: cs d₂) d₁)) d₂
                (List.replicate n () ++ Function.update (Function.update
                  (Function.update cs src (List.replicate n ())) d₁ (() :: cs d₁)) d₂
                    (() :: cs d₂) d₂)
        = Function.update (Function.update (Function.update cs src []) d₁
            (List.replicate (n + 1) () ++ cs d₁)) d₂
              (List.replicate (n + 1) () ++ cs d₂) := by
      funext d
      simp only [Function.update_apply]
      split_ifs <;> simp_all [List.replicate_succ, replicate_cons_append]
    rw [hst] at hrest
    have h3 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (n + 1) = n + 1 + 1 := by omega
    rw [hc] at h3
    exact h3

/-- **Clearing a counter**: `n + 1` transitions, nothing else touched. -/
theorem clear_run {L cont : Λ} {d : Ctr} (hL : M L = clearStmt d L cont) :
    ∀ (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs d = List.replicate n () →
        RunsTo M (n + 1) (cfg s L bs o cs)
          (cfg .start cont bs o (Function.update cs d [])) := by
  intro n
  induction n with
  | zero =>
    intro s bs o cs h
    rw [ctr_eq_self cs d h]
    exact RunsTo.one (step_clear_nil L d L cont hL s bs o cs h)
  | succ n ih =>
    intro s bs o cs h
    have hcons : cs d = () :: List.replicate n () := by rw [h, List.replicate_succ]
    have hstep := step_clear_cons L d L cont hL s bs o cs _ hcons
    have hrest := ih .start bs o _ (Function.update_self d _ cs)
    rw [ctr_idem] at hrest
    have h2 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (n + 1) = n + 1 + 1 := by omega
    rw [hc] at h2
    exact h2

/-- **Equal tallies compare equal**: both counters are emptied in exactly `n + 1`
transitions. -/
theorem eq_run_eq {L eqL neqL : Λ} {a b : Ctr} (hL : M L = eqStmt a b L eqL neqL)
    (hab : b ≠ a) :
    ∀ (n : Nat) (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs a = List.replicate n () → cs b = List.replicate n () →
        RunsTo M (n + 1) (cfg s L bs o cs)
          (cfg .start eqL bs o (Function.update (Function.update cs a []) b [])) := by
  intro n
  induction n with
  | zero =>
    intro s bs o cs ha hb
    have hst : Function.update (Function.update cs a []) b [] = cs := by
      funext d
      simp only [Function.update_apply]
      split_ifs <;> simp_all
    rw [hst]
    exact RunsTo.one (step_eq_aEmpty_bEmpty L a b L eqL neqL hL s bs o cs ha hb)
  | succ n ih =>
    intro s bs o cs ha hb
    have hca : cs a = () :: List.replicate n () := by rw [ha, List.replicate_succ]
    have hcb : Function.update cs a (List.replicate n ()) b = () :: List.replicate n () := by
      rw [Function.update_of_ne hab, hb, List.replicate_succ]
    have hstep := step_eq_both L a b L eqL neqL hL s bs o cs _ _ hca hcb
    have ha' : Function.update (Function.update cs a (List.replicate n ())) b
        (List.replicate n ()) a = List.replicate n () := by
      rw [Function.update_of_ne (Ne.symm hab), Function.update_self]
    have hb' : Function.update (Function.update cs a (List.replicate n ())) b
        (List.replicate n ()) b = List.replicate n () := Function.update_self b _ _
    have hrest := ih .start bs o _ ha' hb'
    have hst : Function.update (Function.update (Function.update
          (Function.update cs a (List.replicate n ())) b (List.replicate n ())) a []) b []
        = Function.update (Function.update cs a []) b [] := by
      funext d
      simp only [Function.update_apply]
      split_ifs <;> rfl
    rw [hst] at hrest
    have h2 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (n + 1) = n + 1 + 1 := by omega
    rw [hc] at h2
    exact h2

/-- **Unequal tallies compare unequal**: the machine reaches the mismatch label within
`min + 1` transitions, with both counters no higher than they started — enough for the clears
that follow. -/
theorem eq_run_ne {L eqL neqL : Λ} {a b : Ctr} (hL : M L = eqStmt a b L eqL neqL)
    (hab : b ≠ a) :
    ∀ (na nb : Nat), na ≠ nb → ∀ (s : St) (bs o : List Bool) (cs : Ctr → List Unit),
      cs a = List.replicate na () → cs b = List.replicate nb () →
        ∃ (j : Nat) (ya yb : List Unit), j ≤ min na nb + 1 ∧ ya.length ≤ na ∧
          yb.length ≤ nb ∧
          RunsTo M j (cfg s L bs o cs)
            (cfg .start neqL bs o (Function.update (Function.update cs a ya) b yb)) := by
  intro na
  induction na with
  | zero =>
    intro nb hne s bs o cs ha hb
    match nb, hne with
    | 0, hne => exact absurd rfl hne
    | m + 1, _ =>
      have hcb : cs b = () :: List.replicate m () := by rw [hb, List.replicate_succ]
      have hstep := step_eq_aEmpty_bCons L a b L eqL neqL hL s bs o cs _ ha hcb
      refine ⟨1, [], List.replicate m (), by simp, by simp, by simp, ?_⟩
      have hst : Function.update cs b (List.replicate m ())
          = Function.update (Function.update cs a []) b (List.replicate m ()) := by
        funext d
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      rw [← hst]
      exact RunsTo.one hstep
  | succ k ih =>
    intro nb hne s bs o cs ha hb
    have hca : cs a = () :: List.replicate k () := by rw [ha, List.replicate_succ]
    match nb with
    | 0 =>
      have hcb : Function.update cs a (List.replicate k ()) b = [] := by
        rw [Function.update_of_ne hab, hb, List.replicate_zero]
      have hstep := step_eq_aCons_bEmpty L a b L eqL neqL hL s bs o cs _ hca hcb
      refine ⟨1, List.replicate k (), [], by simp, by simp, by simp, ?_⟩
      have hst : Function.update cs a (List.replicate k ())
          = Function.update (Function.update cs a (List.replicate k ())) b [] := by
        funext d
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      rw [← hst]
      exact RunsTo.one hstep
    | m + 1 =>
      have hkm : k ≠ m := by omega
      have hcb : Function.update cs a (List.replicate k ()) b = () :: List.replicate m () := by
        rw [Function.update_of_ne hab, hb, List.replicate_succ]
      have hstep := step_eq_both L a b L eqL neqL hL s bs o cs _ _ hca hcb
      have ha' : Function.update (Function.update cs a (List.replicate k ())) b
          (List.replicate m ()) a = List.replicate k () := by
        rw [Function.update_of_ne (Ne.symm hab), Function.update_self]
      have hb' : Function.update (Function.update cs a (List.replicate k ())) b
          (List.replicate m ()) b = List.replicate m () := Function.update_self b _ _
      obtain ⟨j, ya, yb, hj, hya, hyb, hrun⟩ := ih m hkm .start bs o _ ha' hb'
      refine ⟨1 + j, ya, yb, by omega, by omega, by omega, ?_⟩
      have hst : Function.update (Function.update (Function.update
            (Function.update cs a (List.replicate k ())) b (List.replicate m ())) a ya) b yb
          = Function.update (Function.update cs a ya) b yb := by
        funext d
        simp only [Function.update_apply]
        split_ifs <;> rfl
      rw [hst] at hrun
      exact RunsTo.trans (RunsTo.one hstep) hrun

/-- **Restoring the input**: the echoed output moves back onto the input stack in exactly
`|out| + 1` transitions, in its original order, with the counters untouched. -/
theorem restore_run {L cont : Λ} (hL : M L = restoreStmt L cont) :
    ∀ (o : List Bool) (s : St) (bs : List Bool) (cs : Ctr → List Unit),
      RunsTo M (o.length + 1) (cfg s L bs o cs)
        (cfg .start cont (o.reverse ++ bs) [] cs) := by
  intro o
  induction o with
  | nil =>
    intro s bs cs
    simpa using RunsTo.one (step_restore_nil L L cont hL s bs cs)
  | cons b o ih =>
    intro s bs cs
    have hstep := step_restore_cons L L cont hL s bs b o cs
    have hrest := ih (.got b) (b :: bs) cs
    have h2 := RunsTo.trans (RunsTo.one hstep) hrest
    have hc : 1 + (o.length + 1) = (b :: o).length + 1 := by simp; omega
    rw [hc] at h2
    have hrev : o.reverse ++ (b :: bs) = (b :: o).reverse ++ bs := by simp
    rw [hrev] at h2
    exact h2

/-- **Echoing the rest of the input**: whatever is left moves onto the output stack in
exactly `|bits| + 1` transitions, so the output holds the whole encoding reversed again. -/
theorem shift_run {L cont : Λ} (hL : M L = shiftStmt L cont) :
    ∀ (bs : List Bool) (s : St) (o : List Bool) (cs : Ctr → List Unit),
      RunsTo M (bs.length + 1) (cfg s L bs o cs)
        (cfg .start cont [] (bs.reverse ++ o) cs) := by
  intro bs
  induction bs with
  | nil =>
    intro s o cs
    simpa using RunsTo.one (step_shift_nil L L cont hL s o cs)
  | cons b bs ih =>
    intro s o cs
    have h := RunsTo.trans (RunsTo.one (step_shift_cons L L cont hL s b bs o cs))
      (ih (.got b) (b :: o) cs)
    have hc : 1 + (bs.length + 1) = (b :: bs).length + 1 := by simp; omega
    rw [hc] at h
    have hrev : bs.reverse ++ (b :: o) = (b :: bs).reverse ++ o := by simp
    rw [hrev] at h
    exact h

/-- **Discarding the rest of the input**: exactly `|bits| + 1` transitions, nothing else
touched. -/
theorem clearInp_run {L cont : Λ} (hL : M L = clearInpStmt L cont) :
    ∀ (bs : List Bool) (s : St) (o : List Bool) (cs : Ctr → List Unit),
      RunsTo M (bs.length + 1) (cfg s L bs o cs) (cfg .start cont [] o cs) := by
  intro bs
  induction bs with
  | nil =>
    intro s o cs
    simpa using RunsTo.one (step_clearInp_nil L L cont hL s o cs)
  | cons b bs ih =>
    intro s o cs
    have h := RunsTo.trans (RunsTo.one (step_clearInp_cons L L cont hL s b bs o cs))
      (ih .start o cs)
    have hc : 1 + (bs.length + 1) = (b :: bs).length + 1 := by simp; omega
    rw [hc] at h
    exact h

/-- **Reading a serialized state into tallies**: exactly `2 * index + 4` transitions — one per
bit — leaving the index on `dNum`, the tag on `dTag`, the consumed bits reversed on the output
stack, and the suffix unread. -/
theorem stateTally_run {T1 T2 N1 N2 cont : Λ} {dTag dNum : Ctr}
    (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecondTally dTag N1 N1)
    (h3 : M N1 = pairFirst N2) (h4 : M N2 = numSecondCtr dNum N1 cont) (hne : dNum ≠ dTag)
    (x : Nat ⊕ Nat) (bs o : List Bool) (cs : Ctr → List Unit) :
    RunsTo M (2 * idxOf x + 4) (cfg .start T1 (encStateB x ++ bs) o cs)
      (cfg .start cont bs ((encStateB x).reverse ++ o)
        (Function.update (Function.update cs dTag (List.replicate (tagOf x) () ++ cs dTag))
          dNum (List.replicate (idxOf x) () ++ cs dNum))) := by
  cases x with
  | inl i =>
    have hbits : encStateB (Sum.inl i) ++ bs = true :: false :: (encNum i ++ bs) := by
      simp [encStateB, encTag, encNum]
    have hout : (encStateB (Sum.inl i)).reverse ++ o
        = (encNum i).reverse ++ (false :: true :: o) := by
      simp [encStateB, encTag]
    have hst : Function.update (Function.update cs dTag
          (List.replicate (tagOf (Sum.inl i)) () ++ cs dTag)) dNum
            (List.replicate (idxOf (Sum.inl i)) () ++ cs dNum)
        = Function.update cs dNum (List.replicate i () ++ cs dNum) := by
      simp only [tagOf, idxOf, List.replicate_zero, List.nil_append, Function.update_eq_self]
    rw [hbits, hout, hst]
    have hstep : RunsTo M (1 + 1) (cfg .start T1 (true :: false :: (encNum i ++ bs)) o cs)
        (cfg .start N1 (encNum i ++ bs) (false :: true :: o) cs) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true _ o cs))
        (RunsTo.one (step_tagTally_left T2 dTag N1 N1 h2 _ (true :: o) cs))
    have hnum := numCtr_run (d := dNum) h3 h4 i bs (false :: true :: o) cs
    have h5 := RunsTo.trans hstep hnum
    have hc : 1 + 1 + (2 * i + 2) = 2 * idxOf (Sum.inl i) + 4 := by
      simp only [idxOf]
      omega
    rw [hc] at h5
    exact h5
  | inr j =>
    have hbits : encStateB (Sum.inr j) ++ bs = true :: true :: (encNum j ++ bs) := by
      simp [encStateB, encTag, encNum]
    have hout : (encStateB (Sum.inr j)).reverse ++ o
        = (encNum j).reverse ++ (true :: true :: o) := by
      simp [encStateB, encTag]
    rw [hbits, hout]
    have hstep : RunsTo M (1 + 1) (cfg .start T1 (true :: true :: (encNum j ++ bs)) o cs)
        (cfg .start N1 (encNum j ++ bs) (true :: true :: o)
          (Function.update cs dTag (() :: cs dTag))) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true _ o cs))
        (RunsTo.one (step_tagTally_right T2 dTag N1 N1 h2 _ (true :: o) cs))
    have hnum := numCtr_run (d := dNum) h3 h4 j bs (true :: true :: o)
      (Function.update cs dTag (() :: cs dTag))
    have hst : Function.update (Function.update cs dTag (() :: cs dTag)) dNum
          (List.replicate j () ++ Function.update cs dTag (() :: cs dTag) dNum)
        = Function.update (Function.update cs dTag
            (List.replicate (tagOf (Sum.inr j)) () ++ cs dTag)) dNum
              (List.replicate (idxOf (Sum.inr j)) () ++ cs dNum) := by
      rw [Function.update_of_ne hne]
      simp only [tagOf, idxOf, List.replicate_succ, List.replicate_zero, List.nil_append,
        List.cons_append]
    rw [hst] at hnum
    have h5 := RunsTo.trans hstep hnum
    have hc : 1 + 1 + (2 * j + 2) = 2 * idxOf (Sum.inr j) + 4 := by
      simp only [idxOf]
      omega
    rw [hc] at h5
    exact h5

end Stages

section Framed

variable {base : Ctr → List Unit}

/-! ## The validator's counter states

`wst` records the heights of the ten stacks the validator uses. Every stage moves between
states of that shape, so these ten update lemmas are all the bookkeeping the composition
needs. -/

theorem unit_replicate (l : List Unit) : l = List.replicate l.length () :=
  Machine.unit_list_eq _ _ (by simp)

theorem wst_key (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .key (List.replicate m ())
      = wst base m nkt ni nit na nat nb nbt fl rem := by
  funext d; cases d <;> simp [wst]

theorem wst_keyTag (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .keyTag (List.replicate m ())
      = wst base nk m ni nit na nat nb nbt fl rem := by
  funext d; cases d <;> simp [wst]

theorem wst_item (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .item (List.replicate m ())
      = wst base nk nkt m nit na nat nb nbt fl rem := by
  funext d; cases d <;> simp [wst]

theorem wst_itemTag (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .itemTag (List.replicate m ())
      = wst base nk nkt ni m na nat nb nbt fl rem := by
  funext d; cases d <;> simp [wst]

theorem wst_aux (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .aux (List.replicate m ())
      = wst base nk nkt ni nit m nat nb nbt fl rem := by
  funext d; cases d <;> simp [wst]

theorem wst_auxTag (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .auxTag (List.replicate m ())
      = wst base nk nkt ni nit na m nb nbt fl rem := by
  funext d; cases d <;> simp [wst]

theorem wst_bak (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .bak (List.replicate m ())
      = wst base nk nkt ni nit na nat m nbt fl rem := by
  funext d; cases d <;> simp [wst]

theorem wst_bakTag (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .bakTag (List.replicate m ())
      = wst base nk nkt ni nit na nat nb m fl rem := by
  funext d; cases d <;> simp [wst]

theorem wst_flag (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .flag (List.replicate m ())
      = wst base nk nkt ni nit na nat nb nbt m rem := by
  funext d; cases d <;> simp [wst]

theorem wst_c0 (nk nkt ni nit na nat nb nbt fl rem m : Nat) :
    Function.update (wst base nk nkt ni nit na nat nb nbt fl rem) .c0 (List.replicate m ())
      = wst base nk nkt ni nit na nat nb nbt fl m := by
  funext d; cases d <;> simp [wst]

theorem wkey_eq (k : Nat ⊕ Nat) (fl rem : Nat) :
    wkey base k fl rem = wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl rem := rfl

/-- The tag and the index together determine a tagged state. -/
theorem sum_eq_of {x k : Nat ⊕ Nat} (hi : idxOf x = idxOf k) (ht : tagOf x = tagOf k) :
    x = k := by
  cases x with
  | inl i =>
    cases k with
    | inl j => simp only [idxOf] at hi; rw [hi]
    | inr j => simp only [tagOf] at ht; exact absurd ht (by simp)
  | inr i =>
    cases k with
    | inl j => simp only [tagOf] at ht; exact absurd ht (by simp)
    | inr j => simp only [idxOf] at hi; rw [hi]

theorem sum_ne_of_idx {x k : Nat ⊕ Nat} (hi : idxOf x ≠ idxOf k) : x ≠ k := by
  intro h
  rw [h] at hi
  exact absurd rfl hi

theorem sum_ne_of_tag {x k : Nat ⊕ Nat} (ht : tagOf x ≠ tagOf k) : x ≠ k := by
  intro h
  rw [h] at ht
  exact absurd rfl ht

/-! ## Data lemmas the scan needs -/

theorem nil_rep : ([] : List Unit) = List.replicate 0 () := rfl

theorem tagOf_le (x : Nat ⊕ Nat) : tagOf x ≤ 1 := by
  cases x <;> simp [tagOf]

theorem countMatches_cons (k x : Nat ⊕ Nat) (xs : List (Nat ⊕ Nat)) :
    countMatches k (x :: xs) = (if x = k then 1 else 0) + countMatches k xs := by
  rw [countMatches, countMatches, List.filter_cons]
  by_cases h : x = k
  · simp [h]
    omega
  · simp [h]

theorem countMatches_pos_iff (k : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat)) :
    0 < countMatches k ss ↔ k ∈ ss := by
  induction ss with
  | nil => simp [countMatches]
  | cons x xs ih =>
    rw [countMatches_cons]
    by_cases h : x = k
    · simp [h]
    · have h' : k ≠ x := Ne.symm h
      simp [h, h', ih]

theorem elemsBitsOf_cons (x : Nat ⊕ Nat) (xs : List (Nat ⊕ Nat)) :
    elemsBitsOf (x :: xs) = encStateB x ++ elemsBitsOf xs := by
  rw [elemsBitsOf, elemsBitsOf, List.flatMap_cons]

theorem noCtr_eq : noCtr = wst noCtr 0 0 0 0 0 0 0 0 0 0 := by
  funext d
  cases d <;> rfl

theorem specState_sound (x : Nat ⊕ Nat) (bs rest : List Bool)
    (h : specState bs = some (x, rest)) : bs = encStateB x ++ rest :=
  (Grammar.fStateAt_valid Grammar.readsQuery_self .st .sn rfl).sound x bs rest h

theorem length_encStateB (x : Nat ⊕ Nat) : (encStateB x).length = 2 * idxOf x + 4 := by
  cases x <;> simp [encStateB, encTag, idxOf, Grammar.length_encNum]

/-- **A malformed serialized state rejects**, within `|bits| + 4` transitions. -/
theorem stateTally_fail {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {T1 T2 N1 N2 cont : Λ}
    {dTag dNum : Ctr} (h1 : M T1 = pairFirst T2) (h2 : M T2 = tagSecondTally dTag N1 N1)
    (h3 : M N1 = pairFirst N2) (h4 : M N2 = numSecondCtr dNum N1 cont) :
    ∀ (bs : List Bool), specState bs = none → ∀ (o : List Bool) (cs : Ctr → List Unit),
      ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit), j ≤ bs.length + 4 ∧
        RunsTo M j (cfg .start T1 bs o cs) (hlt .reject bs' o' cs') := by
  intro bs h o cs
  match bs with
  | [] =>
    exact ⟨1, _, _, _, by simp, RunsTo.one (step_pairFirst_nil T1 T2 h1 .start o cs)⟩
  | [b] =>
    exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
      (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start b [] o cs))
      (RunsTo.one (step_tagTally_nil T2 dTag N1 N1 h2 b (b :: o) cs))⟩
  | false :: b :: bs' =>
    exact ⟨1 + 1, _, _, _, by simp, RunsTo.trans
      (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start false (b :: bs') o cs))
      (RunsTo.one (step_tagTally_bad T2 dTag N1 N1 h2 b bs' (false :: o) cs))⟩
  | true :: false :: bs' =>
    have hnum : specNum bs' = none := by
      rw [specState, tagSpec] at h
      cases hd : specNum bs' with
      | none => rfl
      | some p => rw [hd] at h; exact absurd h (by simp)
    have hstep : RunsTo M (1 + 1) (cfg .start T1 (true :: false :: bs') o cs)
        (cfg .start N1 bs' (false :: true :: o) cs) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (false :: bs') o cs))
        (RunsTo.one (step_tagTally_left T2 dTag N1 N1 h2 bs' (true :: o) cs))
    obtain ⟨j, bs'', o', cs', hj, hrun⟩ :=
      numCtr_fail (d := dNum) h3 h4 bs'.length bs' le_rfl hnum (false :: true :: o) cs
    refine ⟨1 + 1 + j, bs'', o', cs', ?_, RunsTo.trans hstep hrun⟩
    simp only [List.length_cons]
    omega
  | true :: true :: bs' =>
    have hnum : specNum bs' = none := by
      rw [specState, tagSpec] at h
      cases hd : specNum bs' with
      | none => rfl
      | some p => rw [hd] at h; exact absurd h (by simp)
    have hstep : RunsTo M (1 + 1) (cfg .start T1 (true :: true :: bs') o cs)
        (cfg .start N1 bs' (true :: true :: o) (Function.update cs dTag (() :: cs dTag))) :=
      RunsTo.trans (RunsTo.one (step_pairFirst_cons T1 T2 h1 .start true (true :: bs') o cs))
        (RunsTo.one (step_tagTally_right T2 dTag N1 N1 h2 bs' (true :: o) cs))
    obtain ⟨j, bs'', o', cs', hj, hrun⟩ :=
      numCtr_fail (d := dNum) h3 h4 bs'.length bs' le_rfl hnum (true :: true :: o)
        (Function.update cs dTag (() :: cs dTag))
    refine ⟨1 + 1 + j, bs'', o', cs', ?_, RunsTo.trans hstep hrun⟩
    simp only [List.length_cons]
    omega

/-! ## The scan, for any machine carrying a scan site

The loop is proved once against `ScanOk`, so the same machinery serves the standalone
validator and a traversal embedded in the decoder's own machine — the field-routing
interface an edge or rule scan reuses. -/

section ScanAt

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

/-! ### The scan, generic in the item reader

The loop body is proved once against `CmpOk`; reading one item is a hypothesis (`ItemOk`), so
the same scan serves a table of serialized states and a table of bare unary numbers. -/

section Generic

variable {α : Type} {enc : α → List Bool} {cost : α → Nat} {ix tg : α → Nat}

/-- **The four clears**: whatever the comparison left, the item and copy stacks are empty when
the loop resumes, in exactly one transition more than their total height. -/
theorem clears_run_gen (cp : CmpSite Λ) (hc : CmpOk M cp)
    (nk nkt ni nit na nat nb nbt fl rem : Nat) (bs o : List Bool) :
    RunsTo M (ni + 1 + (na + 1) + (nit + 1) + (nat + 1))
      (cfg .start cp.clrI bs o (wst base nk nkt ni nit na nat nb nbt fl rem))
      (cfg .start cp.sloop bs o (wst base nk nkt 0 0 0 0 nb nbt fl rem)) := by
  have h1 : RunsTo M (ni + 1)
      (cfg .start cp.clrI bs o (wst base nk nkt ni nit na nat nb nbt fl rem))
      (cfg .start cp.clrA bs o (wst base nk nkt 0 nit na nat nb nbt fl rem)) := by
    have h := clear_run (M := M) (L := cp.clrI) (cont := cp.clrA)
      (d := Ctr.item) hc.hclrI ni .start bs o (wst base nk nkt ni nit na nat nb nbt fl rem) rfl
    rw [nil_rep, wst_item] at h
    exact h
  have h2 : RunsTo M (na + 1)
      (cfg .start cp.clrA bs o (wst base nk nkt 0 nit na nat nb nbt fl rem))
      (cfg .start cp.clrIT bs o (wst base nk nkt 0 nit 0 nat nb nbt fl rem)) := by
    have h := clear_run (M := M) (L := cp.clrA) (cont := cp.clrIT)
      (d := Ctr.aux) hc.hclrA na .start bs o (wst base nk nkt 0 nit na nat nb nbt fl rem) rfl
    rw [nil_rep, wst_aux] at h
    exact h
  have h3 : RunsTo M (nit + 1)
      (cfg .start cp.clrIT bs o (wst base nk nkt 0 nit 0 nat nb nbt fl rem))
      (cfg .start cp.clrAT bs o (wst base nk nkt 0 0 0 nat nb nbt fl rem)) := by
    have h := clear_run (M := M) (L := cp.clrIT) (cont := cp.clrAT)
      (d := Ctr.itemTag) hc.hclrIT nit .start bs o (wst base nk nkt 0 nit 0 nat nb nbt fl rem) rfl
    rw [nil_rep, wst_itemTag] at h
    exact h
  have h4 : RunsTo M (nat + 1)
      (cfg .start cp.clrAT bs o (wst base nk nkt 0 0 0 nat nb nbt fl rem))
      (cfg .start cp.sloop bs o (wst base nk nkt 0 0 0 0 nb nbt fl rem)) := by
    have h := clear_run (M := M) (L := cp.clrAT) (cont := cp.sloop)
      (d := Ctr.auxTag) hc.hclrAT nat .start bs o (wst base nk nkt 0 0 0 nat nb nbt fl rem) rfl
    rw [nil_rep, wst_auxTag] at h
    exact h
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans h1 h2) h3) h4

/-- The dispatch, the tally, and the key's duplication and restoration: the deterministic
prefix of every iteration. -/
theorem item_prefix_gen (cp : CmpSite Λ) (hc : CmpOk M cp)
    (hitem : ItemOk M cp.entry cp.dupK enc cost ix tg) (k : Nat ⊕ Nat) (x : α)
    (bs o : List Bool) (fl rem : Nat) :
    RunsTo M
        (1 + (cost x) + (idxOf k + 1) + (tagOf k + 1) + (idxOf k + 1)
          + (tagOf k + 1))
      (cfg .start cp.sloop (enc x ++ bs) o (wkey base k fl (rem + 1)))
      (cfg .start cp.eqI bs ((enc x).reverse ++ o)
        (wst base (idxOf k) (tagOf k) (ix x) (tg x) (idxOf k) (tagOf k) 0 0 fl rem)) := by
  -- the loop dispatches
  have hdis : RunsTo M 1
      (cfg .start cp.sloop (enc x ++ bs) o (wkey base k fl (rem + 1)))
      (cfg .start cp.entry (enc x ++ bs) o (wkey base k fl rem)) := by
    have h := step_loopCtr_cons (M := M) cp.sloop cp.entry cp.fin Ctr.c0 hc.hloop
      .start (enc x ++ bs) o (wkey base k fl (rem + 1)) (List.replicate rem ())
      (by rw [wkey_eq]; exact List.replicate_succ)
    rw [wkey_eq, wst_c0, ← wkey_eq] at h
    exact RunsTo.one h
  -- the item is tallied
  have htal : RunsTo M (cost x)
      (cfg .start cp.entry (enc x ++ bs) o (wkey base k fl rem))
      (cfg .start cp.dupK bs ((enc x).reverse ++ o)
        (wst base (idxOf k) (tagOf k) (ix x) (tg x) 0 0 0 0 fl rem)) := by
    have h := hitem.run x bs o (wkey base k fl rem)
    have e1 : wkey base k fl rem Ctr.itemTag = [] := rfl
    have e2 : wkey base k fl rem Ctr.item = [] := rfl
    rw [e1, e2, List.append_nil, List.append_nil, wkey_eq, wst_itemTag, wst_item] at h
    exact h
  -- the key is duplicated
  have hdup : RunsTo M (idxOf k + 1)
      (cfg .start cp.dupK bs ((enc x).reverse ++ o)
        (wst base (idxOf k) (tagOf k) (ix x) (tg x) 0 0 0 0 fl rem))
      (cfg .start cp.dupKT bs ((enc x).reverse ++ o)
        (wst base 0 (tagOf k) (ix x) (tg x) (idxOf k) 0 (idxOf k) 0 fl rem)) := by
    have h := dup_run (M := M) (L := cp.dupK) (cont := cp.dupKT)
      (src := Ctr.key) (d₁ := Ctr.aux) (d₂ := Ctr.bak) hc.hdupK (by decide) (by decide)
      (by decide) (idxOf k) .start bs ((enc x).reverse ++ o)
      (wst base (idxOf k) (tagOf k) (ix x) (tg x) 0 0 0 0 fl rem) rfl
    have e1 : wst base (idxOf k) (tagOf k) (ix x) (tg x) 0 0 0 0 fl rem Ctr.aux = [] := rfl
    have e2 : wst base (idxOf k) (tagOf k) (ix x) (tg x) 0 0 0 0 fl rem Ctr.bak = [] := rfl
    rw [e1, e2, List.append_nil, nil_rep, wst_key, wst_aux, wst_bak] at h
    exact h
  -- and its tag
  have hdupT : RunsTo M (tagOf k + 1)
      (cfg .start cp.dupKT bs ((enc x).reverse ++ o)
        (wst base 0 (tagOf k) (ix x) (tg x) (idxOf k) 0 (idxOf k) 0 fl rem))
      (cfg .start cp.rstK bs ((enc x).reverse ++ o)
        (wst base 0 0 (ix x) (tg x) (idxOf k) (tagOf k) (idxOf k) (tagOf k) fl rem)) := by
    have h := dup_run (M := M) (L := cp.dupKT) (cont := cp.rstK)
      (src := Ctr.keyTag) (d₁ := Ctr.auxTag) (d₂ := Ctr.bakTag) hc.hdupKT (by decide) (by decide)
      (by decide) (tagOf k) .start bs ((enc x).reverse ++ o)
      (wst base 0 (tagOf k) (ix x) (tg x) (idxOf k) 0 (idxOf k) 0 fl rem) rfl
    have e1 : wst base 0 (tagOf k) (ix x) (tg x) (idxOf k) 0 (idxOf k) 0 fl rem
        Ctr.auxTag = [] := rfl
    have e2 : wst base 0 (tagOf k) (ix x) (tg x) (idxOf k) 0 (idxOf k) 0 fl rem
        Ctr.bakTag = [] := rfl
    rw [e1, e2, List.append_nil, nil_rep, wst_keyTag, wst_auxTag, wst_bakTag] at h
    exact h
  -- the key is restored
  have hrst : RunsTo M (idxOf k + 1)
      (cfg .start cp.rstK bs ((enc x).reverse ++ o)
        (wst base 0 0 (ix x) (tg x) (idxOf k) (tagOf k) (idxOf k) (tagOf k) fl rem))
      (cfg .start cp.rstKT bs ((enc x).reverse ++ o)
        (wst base (idxOf k) 0 (ix x) (tg x) (idxOf k) (tagOf k) 0 (tagOf k) fl rem)) := by
    have h := copy_run (M := M) (L := cp.rstK) (cont := cp.rstKT)
      (src := Ctr.bak) (dst := Ctr.key) hc.hrstK (by decide) (idxOf k) .start bs
      ((enc x).reverse ++ o)
      (wst base 0 0 (ix x) (tg x) (idxOf k) (tagOf k) (idxOf k) (tagOf k) fl rem) rfl
    have e1 : wst base 0 0 (ix x) (tg x) (idxOf k) (tagOf k) (idxOf k) (tagOf k) fl rem
        Ctr.key = [] := rfl
    rw [e1, List.append_nil, nil_rep, wst_bak, wst_key] at h
    exact h
  -- and its tag
  have hrstT : RunsTo M (tagOf k + 1)
      (cfg .start cp.rstKT bs ((enc x).reverse ++ o)
        (wst base (idxOf k) 0 (ix x) (tg x) (idxOf k) (tagOf k) 0 (tagOf k) fl rem))
      (cfg .start cp.eqI bs ((enc x).reverse ++ o)
        (wst base (idxOf k) (tagOf k) (ix x) (tg x) (idxOf k) (tagOf k) 0 0 fl rem)) := by
    have h := copy_run (M := M) (L := cp.rstKT) (cont := cp.eqI)
      (src := Ctr.bakTag) (dst := Ctr.keyTag) hc.hrstKT (by decide) (tagOf k) .start bs
      ((enc x).reverse ++ o)
      (wst base (idxOf k) 0 (ix x) (tg x) (idxOf k) (tagOf k) 0 (tagOf k) fl rem) rfl
    have e1 : wst base (idxOf k) 0 (ix x) (tg x) (idxOf k) (tagOf k) 0 (tagOf k) fl rem
        Ctr.keyTag = [] := rfl
    rw [e1, List.append_nil, nil_rep, wst_bakTag, wst_keyTag] at h
    exact h
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hdis htal) hdup)
    hdupT) hrst) hrstT

/-- **One item of the scan.** The loop dispatches, the item is tallied and compared against
the key — index and tag — a match is recorded on the flag, and the work stacks are cleared, so
the loop resumes with the key intact. The flag grows **exactly when the item is the key**. -/
theorem item_run_gen (cp : CmpSite Λ) (hc : CmpOk M cp)
    (hitem : ItemOk M cp.entry cp.dupK enc cost ix tg) (k : Nat ⊕ Nat) (x : α)
    (bs o : List Bool) (fl rem : Nat) :
    ∃ (j : Nat), j ≤ itemBoundG (idxOf k) (ix x) ∧
      RunsTo M j
        (cfg .start cp.sloop (enc x ++ bs) o (wkey base k fl (rem + 1)))
        (cfg .start cp.sloop bs ((enc x).reverse ++ o)
          (wkey base k (if ix x = idxOf k ∧ tg x = tagOf k then fl + 1 else fl) rem)) := by
  have hpre := item_prefix_gen (base := base) cp hc hitem k x bs o fl rem
  have htk := tagOf_le k
  have htx := hitem.tag_le x
  have hcx := hitem.cost_le x
  by_cases hidx : ix x = idxOf k
  · have haux : wst base (idxOf k) (tagOf k) (ix x) (tg x) (idxOf k) (tagOf k) 0 0 fl rem
        Ctr.aux = List.replicate (ix x) () := by
      show List.replicate (idxOf k) () = List.replicate (ix x) ()
      rw [hidx]
    have heqI : RunsTo M (ix x + 1)
        (cfg .start cp.eqI bs ((enc x).reverse ++ o)
          (wst base (idxOf k) (tagOf k) (ix x) (tg x) (idxOf k) (tagOf k) 0 0 fl rem))
        (cfg .start cp.eqT bs ((enc x).reverse ++ o)
          (wst base (idxOf k) (tagOf k) 0 (tg x) 0 (tagOf k) 0 0 fl rem)) := by
      have h := eq_run_eq (M := M) (L := cp.eqI) (eqL := cp.eqT)
        (neqL := cp.clrI) (a := Ctr.item) (b := Ctr.aux) hc.heqI (by decide) (ix x) .start bs
        ((enc x).reverse ++ o)
        (wst base (idxOf k) (tagOf k) (ix x) (tg x) (idxOf k) (tagOf k) 0 0 fl rem) rfl haux
      rw [nil_rep, wst_item, wst_aux] at h
      exact h
    by_cases htag : tg x = tagOf k
    · -- index and tag agree: the item is the key
      have hif : (if ix x = idxOf k ∧ tg x = tagOf k then fl + 1 else fl) = fl + 1 := by
        simp [hidx, htag]
      have hauxT : wst base (idxOf k) (tagOf k) 0 (tg x) 0 (tagOf k) 0 0 fl rem Ctr.auxTag
          = List.replicate (tg x) () := by
        show List.replicate (tagOf k) () = List.replicate (tg x) ()
        rw [htag]
      have heqT : RunsTo M (tg x + 1)
          (cfg .start cp.eqT bs ((enc x).reverse ++ o)
            (wst base (idxOf k) (tagOf k) 0 (tg x) 0 (tagOf k) 0 0 fl rem))
          (cfg .start cp.setF bs ((enc x).reverse ++ o)
            (wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl rem)) := by
        have h := eq_run_eq (M := M) (L := cp.eqT) (eqL := cp.setF)
          (neqL := cp.clrI) (a := Ctr.itemTag) (b := Ctr.auxTag) hc.heqT (by decide) (tg x)
          .start bs ((enc x).reverse ++ o)
          (wst base (idxOf k) (tagOf k) 0 (tg x) 0 (tagOf k) 0 0 fl rem) rfl hauxT
        rw [nil_rep, wst_itemTag, wst_auxTag] at h
        exact h
      have hset : RunsTo M 1
          (cfg .start cp.setF bs ((enc x).reverse ++ o)
            (wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl rem))
          (cfg .start cp.clrI bs ((enc x).reverse ++ o)
            (wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 (fl + 1) rem)) := by
        have h := step_setFlag (M := M) cp.setF cp.clrI hc.hsetF .start bs
          ((enc x).reverse ++ o) (wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl rem)
        have e : (() :: wst base (idxOf k) (tagOf k) 0 0 0 0 0 0 fl rem Ctr.flag)
            = List.replicate (fl + 1) () := by
          show (() :: List.replicate fl ()) = List.replicate (fl + 1) ()
          rw [List.replicate_succ]
        rw [e, wst_flag] at h
        exact RunsTo.one h
      have hclr := clears_run_gen (base := base) cp hc (idxOf k) (tagOf k) 0 0 0 0 0 0 (fl + 1) rem bs
        ((enc x).reverse ++ o)
      rw [hif]
      refine ⟨_, ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hpre heqI) heqT)
        hset) hclr⟩
      rw [itemBoundG]
      omega
    · -- the tags differ
      have hif : (if ix x = idxOf k ∧ tg x = tagOf k then fl + 1 else fl) = fl := by
        simp [htag]
      obtain ⟨j, ya, yb, hj, hya, hyb, hrun⟩ := eq_run_ne (M := M) (L := cp.eqT)
        (eqL := cp.setF) (neqL := cp.clrI) (a := Ctr.itemTag) (b := Ctr.auxTag) hc.heqT
        (by decide) (tg x) (tagOf k) htag .start bs ((enc x).reverse ++ o)
        (wst base (idxOf k) (tagOf k) 0 (tg x) 0 (tagOf k) 0 0 fl rem) rfl rfl
      rw [unit_replicate ya, unit_replicate yb, wst_itemTag, wst_auxTag] at hrun
      have hclr := clears_run_gen (base := base) cp hc (idxOf k) (tagOf k) 0 ya.length 0 yb.length 0 0 fl rem bs
        ((enc x).reverse ++ o)
      rw [hif]
      refine ⟨_, ?_, RunsTo.trans (RunsTo.trans (RunsTo.trans hpre heqI) hrun) hclr⟩
      rw [itemBoundG]
      omega
  · -- the indices differ
    have hif : (if ix x = idxOf k ∧ tg x = tagOf k then fl + 1 else fl) = fl := by
      simp [hidx]
    obtain ⟨j, ya, yb, hj, hya, hyb, hrun⟩ := eq_run_ne (M := M) (L := cp.eqI)
      (eqL := cp.eqT) (neqL := cp.clrI) (a := Ctr.item) (b := Ctr.aux) hc.heqI (by decide)
      (ix x) (idxOf k) hidx .start bs ((enc x).reverse ++ o)
      (wst base (idxOf k) (tagOf k) (ix x) (tg x) (idxOf k) (tagOf k) 0 0 fl rem) rfl rfl
    rw [unit_replicate ya, unit_replicate yb, wst_item, wst_aux] at hrun
    have hclr := clears_run_gen (base := base) cp hc (idxOf k) (tagOf k) ya.length (tg x) yb.length (tagOf k) 0 0
      fl rem bs ((enc x).reverse ++ o)
    rw [hif]
    refine ⟨_, ?_, RunsTo.trans (RunsTo.trans hpre hrun) hclr⟩
    rw [itemBoundG]
    omega

/-- **The scan**: one pass over the list, the key preserved across every comparison, the flag
counting the matches — in at most `scanBound` transitions. -/
theorem scan_run_gen (cp : CmpSite Λ) (hc : CmpOk M cp)
    (hitem : ItemOk M cp.entry cp.dupK enc cost ix tg) (k : Nat ⊕ Nat) :
    ∀ (as : List α) (bs o : List Bool) (fl : Nat),
      ∃ (j : Nat), j ≤ scanBoundG (idxOf k) (as.map ix) ∧
        RunsTo M j
          (cfg .start cp.sloop (as.flatMap enc ++ bs) o (wkey base k fl as.length))
          (cfg .start cp.fin bs ((as.flatMap enc).reverse ++ o)
            (wkey base k (fl + countHits (idxOf k) (tagOf k) ix tg as) 0)) := by
  intro as
  induction as with
  | nil =>
    intro bs o fl
    refine ⟨1, by rw [show ([] : List α).map ix = [] from rfl, scanBoundG], ?_⟩
    have h := step_loopCtr_nil (M := M) cp.sloop cp.entry cp.fin Ctr.c0 hc.hloop
      .start bs o (wkey base k fl 0) rfl
    have he : ([] : List α).flatMap enc = [] := rfl
    have hz : countHits (idxOf k) (tagOf k) ix tg ([] : List α) = 0 := rfl
    rw [he, hz, List.nil_append, List.reverse_nil, List.nil_append, Nat.add_zero]
    have hlen : ([] : List α).length = 0 := rfl
    rw [hlen]
    exact RunsTo.one h
  | cons x xs ih =>
    intro bs o fl
    obtain ⟨j1, hj1, hrun1⟩ :=
      item_run_gen (base := base) cp hc hitem k x (xs.flatMap enc ++ bs) o fl xs.length
    obtain ⟨j2, hj2, hrun2⟩ :=
      ih bs ((enc x).reverse ++ o) (if ix x = idxOf k ∧ tg x = tagOf k then fl + 1 else fl)
    refine ⟨j1 + j2, ?_, ?_⟩
    · rw [show (x :: xs).map ix = ix x :: xs.map ix from rfl, scanBoundG]
      omega
    · have hbits : (x :: xs).flatMap enc ++ bs = enc x ++ (xs.flatMap enc ++ bs) := by
        rw [List.flatMap_cons, List.append_assoc]
      have hlen : (x :: xs).length = xs.length + 1 := by simp
      have hout : ((x :: xs).flatMap enc).reverse ++ o
          = (xs.flatMap enc).reverse ++ ((enc x).reverse ++ o) := by
        rw [List.flatMap_cons, List.reverse_append, List.append_assoc]
      have hfl : (if ix x = idxOf k ∧ tg x = tagOf k then fl + 1 else fl)
            + countHits (idxOf k) (tagOf k) ix tg xs
          = fl + countHits (idxOf k) (tagOf k) ix tg (x :: xs) := by
        rw [show countHits (idxOf k) (tagOf k) ix tg (x :: xs)
          = (if ix x = idxOf k ∧ tg x = tagOf k then 1 else 0)
            + countHits (idxOf k) (tagOf k) ix tg xs from rfl]
        by_cases h : ix x = idxOf k ∧ tg x = tagOf k
        · simp [h]
          omega
        · simp [h]
      rw [hbits, hlen, hout, ← hfl]
      exact RunsTo.trans hrun1 hrun2

end Generic

/-! ### The instance for a table of serialized states -/

theorem cmpOk_of (site : ScanSite Λ) (hs : ScanOk M site) : CmpOk M (cmpOf site) where
  hloop := hs.hloop
  hdupK := hs.hdupK
  hdupKT := hs.hdupKT
  hrstK := hs.hrstK
  hrstKT := hs.hrstKT
  heqI := hs.heqI
  heqT := hs.heqT
  hsetF := hs.hsetF
  hclrI := hs.hclrI
  hclrA := hs.hclrA
  hclrIT := hs.hclrIT
  hclrAT := hs.hclrAT

/-- **A serialized state is a table item**: the tallying state field reads it into
`item`/`itemTag`. -/
theorem itemOk_stateAt {T1 T2 N1 N2 cont : Λ} (h1 : M T1 = pairFirst T2)
    (h2 : M T2 = tagSecondTally .itemTag N1 N1) (h3 : M N1 = pairFirst N2)
    (h4 : M N2 = numSecondCtr .item N1 cont) :
    ItemOk M T1 cont encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf where
  run := fun x bs o cs =>
    stateTally_run (M := M) (T1 := T1) (T2 := T2) (N1 := N1) (N2 := N2) (cont := cont)
      (dTag := Ctr.itemTag) (dNum := Ctr.item) h1 h2 h3 h4 (by decide) x bs o cs
  cost_le := fun _ => Nat.le_refl _
  tag_le := fun x => tagOf_le x

theorem itemOk_state (site : ScanSite Λ) (hs : ScanOk M site) :
    ItemOk M (cmpOf site).entry (cmpOf site).dupK encStateB (fun x => 2 * idxOf x + 4) idxOf
      tagOf where
  run := fun x bs o cs =>
    stateTally_run (M := M) (T1 := site.it1) (T2 := site.it2) (N1 := site.in1)
      (N2 := site.in2) (cont := site.dupK) (dTag := Ctr.itemTag) (dNum := Ctr.item)
      hs.hit1 hs.hit2 hs.hin1 hs.hin2 (by decide) x bs o cs
  cost_le := fun _ => Nat.le_refl _
  tag_le := fun x => tagOf_le x

theorem clears_run_at (site : ScanSite Λ) (hs : ScanOk M site)
    (nk nkt ni nit na nat nb nbt fl rem : Nat) (bs o : List Bool) :
    RunsTo M (ni + 1 + (na + 1) + (nit + 1) + (nat + 1))
      (cfg .start site.clrI bs o (wst base nk nkt ni nit na nat nb nbt fl rem))
      (cfg .start site.sloop bs o (wst base nk nkt 0 0 0 0 nb nbt fl rem)) :=
  clears_run_gen (base := base) (cmpOf site) (cmpOk_of site hs) nk nkt ni nit na nat nb nbt fl
    rem bs o

/-- **One item of the scan.** The loop dispatches, the item is tallied and compared against
the key — index and tag — a match is recorded on the flag, and the work stacks are cleared, so
the loop resumes with the key intact. The flag grows **exactly when the item is the key**. -/
theorem item_run_at (site : ScanSite Λ) (hs : ScanOk M site) (k x : Nat ⊕ Nat)
    (bs o : List Bool) (fl rem : Nat) :
    ∃ (j : Nat), j ≤ itemBound (idxOf k) x ∧
      RunsTo M j
        (cfg .start site.sloop (encStateB x ++ bs) o (wkey base k fl (rem + 1)))
        (cfg .start site.sloop bs ((encStateB x).reverse ++ o)
          (wkey base k (if x = k then fl + 1 else fl) rem)) := by
  obtain ⟨j, hj, hrun⟩ := item_run_gen (base := base) (cmpOf site) (cmpOk_of site hs)
    (itemOk_state site hs) k x bs o fl rem
  refine ⟨j, ?_, ?_⟩
  · rw [itemBound]
    rw [itemBoundG] at hj
    omega
  · have hif : (if idxOf x = idxOf k ∧ tagOf x = tagOf k then fl + 1 else fl)
      = (if x = k then fl + 1 else fl) := by
      by_cases hx : x = k
      · simp [hx]
      · have : ¬ (idxOf x = idxOf k ∧ tagOf x = tagOf k) := by
          intro h
          exact hx (sum_eq_of h.1 h.2)
        simp [hx, this]
    rw [hif] at hrun
    exact hrun

/-- **A bare unary number is a table item**: the number field tallying onto `item` reads it,
and the tag is left at zero — which is why `Sum.inl n` is the key that matches it. This is the
alphabet table's reader. -/
theorem itemOk_num {L1 L2 cont : Λ} (h1 : M L1 = pairFirst L2)
    (h2 : M L2 = numSecondCtr .item L1 cont) :
    ItemOk M L1 cont encNum (fun n => 2 * n + 2) id (fun _ => 0) where
  run := fun n bs o cs => by
    have hid : Function.update cs Ctr.itemTag (List.replicate 0 () ++ cs Ctr.itemTag) = cs := by
      funext d
      simp only [List.replicate_zero, List.nil_append, Function.update_apply]
      split_ifs with hd
      · rw [hd]
      · rfl
    rw [hid]
    exact numCtr_run (M := M) (L1 := L1) (L2 := L2) (cont := cont) (d := Ctr.item) h1 h2 n bs o cs
  cost_le := fun n => by simp only [id]; omega
  tag_le := fun _ => by omega

/-- At most one hit per table item. -/
theorem countHits_le {α : Type} (ki kt : Nat) (ix tg : α → Nat) :
    ∀ (as : List α), countHits ki kt ix tg as ≤ as.length := by
  intro as
  induction as with
  | nil => simp [countHits]
  | cons x xs ih =>
    rw [show countHits ki kt ix tg (x :: xs)
      = (if ix x = ki ∧ tg x = kt then 1 else 0) + countHits ki kt ix tg xs from rfl,
      List.length_cons]
    have h1 : (if ix x = ki ∧ tg x = kt then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega

/-- A number table's hits are positive exactly when the key's index occurs in it. -/
theorem countHits_num_pos (n : Nat) :
    ∀ (ls : List Nat), 0 < countHits n 0 id (fun _ => 0) ls ↔ n ∈ ls := by
  intro ls
  induction ls with
  | nil => simp [countHits]
  | cons x xs ih =>
    rw [show countHits n 0 id (fun _ => 0) (x :: xs)
      = (if id x = n ∧ (fun _ => 0) x = 0 then 1 else 0)
        + countHits n 0 id (fun _ => 0) xs from rfl]
    by_cases hx : x = n
    · simp [hx]
    · have hz : (if id x = n ∧ (fun _ => (0 : Nat)) x = 0 then 1 else 0) = 0 := by
        simp [hx]
      rw [hz, Nat.zero_add, ih]
      simp [Ne.symm hx]

/-- The hits of a state table are the matches of the key. -/
theorem countHits_state (k : Nat ⊕ Nat) :
    ∀ (ss : List (Nat ⊕ Nat)),
      countHits (idxOf k) (tagOf k) idxOf tagOf ss = countMatches k ss := by
  intro ss
  induction ss with
  | nil => rfl
  | cons x xs ih =>
    rw [show countHits (idxOf k) (tagOf k) idxOf tagOf (x :: xs)
      = (if idxOf x = idxOf k ∧ tagOf x = tagOf k then 1 else 0)
        + countHits (idxOf k) (tagOf k) idxOf tagOf xs from rfl, countMatches_cons, ih]
    by_cases hx : x = k
    · simp [hx]
    · have hne : ¬ (idxOf x = idxOf k ∧ tagOf x = tagOf k) := by
        intro h
        exact hx (sum_eq_of h.1 h.2)
      simp [hx, hne]

/-- And a state table's generic bound is its own. -/
theorem scanBoundG_state (kk : Nat) :
    ∀ (ss : List (Nat ⊕ Nat)), scanBoundG kk (ss.map idxOf) = scanBound kk ss := by
  intro ss
  induction ss with
  | nil => rfl
  | cons x xs ih =>
    rw [show (x :: xs).map idxOf = idxOf x :: xs.map idxOf from rfl, scanBoundG, scanBound, ih,
      itemBoundG, itemBound]

/-- **The scan**: one pass over the list, the key preserved across every comparison, the flag
counting the matches — in at most `scanBound` transitions. -/
theorem scan_run_at (site : ScanSite Λ) (hs : ScanOk M site) (k : Nat ⊕ Nat) :
    ∀ (ss : List (Nat ⊕ Nat)) (bs o : List Bool) (fl : Nat),
      ∃ (j : Nat), j ≤ scanBound (idxOf k) ss ∧
        RunsTo M j
          (cfg .start site.sloop (elemsBitsOf ss ++ bs) o (wkey base k fl ss.length))
          (cfg .start site.fin bs ((elemsBitsOf ss).reverse ++ o)
            (wkey base k (fl + countMatches k ss) 0)) := by
  intro ss bs o fl
  obtain ⟨j, hj, hrun⟩ := scan_run_gen (base := base) (cmpOf site) (cmpOk_of site hs)
    (itemOk_state site hs) k ss bs o fl
  rw [scanBoundG_state] at hj
  rw [countHits_state] at hrun
  exact ⟨j, hj, hrun⟩

/-- **A failing item rejects**: the scan runs the well-formed items and the failing one halts
in `reject`, within a bound linear in the input length per item. -/
theorem scan_fail_at (site : ScanSite Λ) (hs : ScanOk M site) (k : Nat ⊕ Nat) (L : Nat)
    (hk : idxOf k ≤ L) :
    ∀ (n : Nat) (bs : List Bool), bs.length ≤ L → decCountB specState n bs = none →
      ∀ (o : List Bool) (fl : Nat),
        ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit),
          j ≤ (n + 1) * (10 * L + 44) ∧
            RunsTo M j (cfg .start site.sloop bs o (wkey base k fl n))
              (hlt .reject bs' o' cs') := by
  intro n
  induction n with
  | zero =>
    intro bs _ h
    rw [decCountB] at h
    exact absurd h (by simp)
  | succ n ih =>
    intro bs hlen h o fl
    rw [decCountB] at h
    cases hsp : specState bs with
    | none =>
      have hdis : RunsTo M 1 (cfg .start site.sloop bs o (wkey base k fl (n + 1)))
          (cfg .start site.it1 bs o (wkey base k fl n)) := by
        have hst := step_loopCtr_cons (M := M) site.sloop site.it1 site.fin Ctr.c0
          hs.hloop .start bs o (wkey base k fl (n + 1)) (List.replicate n ())
          (by rw [wkey_eq]; exact List.replicate_succ)
        rw [wkey_eq, wst_c0, ← wkey_eq] at hst
        exact RunsTo.one hst
      obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
        stateTally_fail (M := M) (T1 := site.it1) (T2 := site.it2)
          (N1 := site.in1) (N2 := site.in2) (cont := site.dupK) (dTag := Ctr.itemTag)
          (dNum := Ctr.item) hs.hit1 hs.hit2 hs.hin1 hs.hin2 bs hsp o (wkey base k fl n)
      refine ⟨1 + j, bs', o', cs', ?_, RunsTo.trans hdis hrun⟩
      have hA : 2 * (10 * L + 44) ≤ (n + 1 + 1) * (10 * L + 44) :=
        Nat.mul_le_mul_right (10 * L + 44) (by omega)
      omega
    | some p =>
      simp only [hsp] at h
      have hc : decCountB specState n p.2 = none := by
        cases hcc : decCountB specState n p.2 with
        | none => rfl
        | some q => simp only [hcc] at h; exact absurd h (by simp)
      have hbs : bs = encStateB p.1 ++ p.2 := specState_sound p.1 bs p.2 hsp
      have hlen2 : p.2.length ≤ L := by
        have := hbs
        rw [this, List.length_append] at hlen
        omega
      have hidx : idxOf p.1 ≤ L := by
        have h2 : (encStateB p.1).length ≤ bs.length := by
          rw [hbs, List.length_append]
          omega
        rw [length_encStateB] at h2
        omega
      obtain ⟨j1, hj1, hrun1⟩ := item_run_at site hs k p.1 p.2 o fl n
      obtain ⟨j2, bs', o', cs', hj2, hrun2⟩ :=
        ih p.2 hlen2 hc ((encStateB p.1).reverse ++ o) (if p.1 = k then fl + 1 else fl)
      refine ⟨j1 + j2, bs', o', cs', ?_, ?_⟩
      · have hb1 : j1 ≤ 10 * L + 32 := by
          rw [itemBound] at hj1
          omega
        have hA : (n + 1 + 1) * (10 * L + 44) = (n + 1) * (10 * L + 44) + (10 * L + 44) :=
          Nat.succ_mul (n + 1) (10 * L + 44)
        omega
      · rw [hbs]
        exact RunsTo.trans hrun1 hrun2

end ScanAt

/-! ## The standalone validator's instance -/

/-- The standalone validator's scan site. -/
def scopeSite : ScanSite WLbl where
  sloop := .sloop
  it1 := .it1
  it2 := .it2
  in1 := .in1
  in2 := .in2
  dupK := .dupK
  dupKT := .dupKT
  rstK := .rstK
  rstKT := .rstKT
  eqI := .eqI
  eqT := .eqT
  setF := .setF
  clrI := .clrI
  clrA := .clrA
  clrIT := .clrIT
  clrAT := .clrAT
  fin := .fin

theorem scopeSite_ok : ScanOk scopeProgram scopeSite where
  hloop := rfl
  hit1 := rfl
  hit2 := rfl
  hin1 := rfl
  hin2 := rfl
  hdupK := rfl
  hdupKT := rfl
  hrstK := rfl
  hrstKT := rfl
  heqI := rfl
  heqT := rfl
  hsetF := rfl
  hclrI := rfl
  hclrA := rfl
  hclrIT := rfl
  hclrAT := rfl

theorem clears_run (nk nkt ni nit na nat nb nbt fl rem : Nat) (bs o : List Bool) :
    RunsTo scopeProgram (ni + 1 + (na + 1) + (nit + 1) + (nat + 1))
      (cfg .start WLbl.clrI bs o (wst base nk nkt ni nit na nat nb nbt fl rem))
      (cfg .start WLbl.sloop bs o (wst base nk nkt 0 0 0 0 nb nbt fl rem)) :=
  clears_run_at scopeSite scopeSite_ok nk nkt ni nit na nat nb nbt fl rem bs o

theorem item_run (k x : Nat ⊕ Nat) (bs o : List Bool) (fl rem : Nat) :
    ∃ (j : Nat), j ≤ itemBound (idxOf k) x ∧
      RunsTo scopeProgram j
        (cfg .start WLbl.sloop (encStateB x ++ bs) o (wkey base k fl (rem + 1)))
        (cfg .start WLbl.sloop bs ((encStateB x).reverse ++ o)
          (wkey base k (if x = k then fl + 1 else fl) rem)) :=
  item_run_at scopeSite scopeSite_ok k x bs o fl rem

theorem scan_run (k : Nat ⊕ Nat) (ss : List (Nat ⊕ Nat)) (bs o : List Bool) (fl : Nat) :
    ∃ (j : Nat), j ≤ scanBound (idxOf k) ss ∧
      RunsTo scopeProgram j
        (cfg .start WLbl.sloop (elemsBitsOf ss ++ bs) o (wkey base k fl ss.length))
        (cfg .start WLbl.fin bs ((elemsBitsOf ss).reverse ++ o)
          (wkey base k (fl + countMatches k ss) 0)) :=
  scan_run_at scopeSite scopeSite_ok k ss bs o fl

theorem scan_fail (k : Nat ⊕ Nat) (L : Nat) (hk : idxOf k ≤ L) (n : Nat) (bs : List Bool)
    (hlen : bs.length ≤ L) (h : decCountB specState n bs = none) (o : List Bool) (fl : Nat) :
    ∃ (j : Nat) (bs' o' : List Bool) (cs' : Ctr → List Unit),
      j ≤ (n + 1) * (10 * L + 44) ∧
        RunsTo scopeProgram j (cfg .start WLbl.sloop bs o (wkey base k fl n))
          (hlt .reject bs' o' cs') :=
  scan_fail_at scopeSite scopeSite_ok k L hk n bs hlen h o fl


/-! ## The validator's other stages -/

/-- The key stage: a tagged index read into the key stacks. -/
theorem key_run (k : Nat ⊕ Nat) (bs o : List Bool) :
    RunsTo scopeProgram (2 * idxOf k + 4)
      (cfg .start WLbl.kt1 (encStateB k ++ bs) o noCtr)
      (cfg .start WLbl.sl1 bs ((encStateB k).reverse ++ o) (wkey noCtr k 0 0)) := by
  rw [wkey_eq]
  have h := stateTally_run (M := scopeProgram) (T1 := WLbl.kt1) (T2 := WLbl.kt2)
    (N1 := WLbl.kn1) (N2 := WLbl.kn2) (cont := WLbl.sl1) (dTag := Ctr.keyTag)
    (dNum := Ctr.key) rfl rfl rfl rfl (by decide) k bs o (wst noCtr 0 0 0 0 0 0 0 0 0 0)
  have e1 : wst noCtr 0 0 0 0 0 0 0 0 0 0 Ctr.keyTag = [] := rfl
  have e2 : wst noCtr 0 0 0 0 0 0 0 0 0 0 Ctr.key = [] := rfl
  rw [e1, e2, List.append_nil, List.append_nil, wst_keyTag, wst_key, ← noCtr_eq] at h
  exact h

/-- The length prefix stage: the loop counter is loaded. -/
theorem prefix_run (k : Nat ⊕ Nat) (n : Nat) (bs o : List Bool) :
    RunsTo scopeProgram (2 * n + 2)
      (cfg .start WLbl.sl1 (encNum n ++ bs) o (wkey noCtr k 0 0))
      (cfg .start WLbl.sloop bs ((encNum n).reverse ++ o) (wkey noCtr k 0 n)) := by
  have h := numCtr_run (M := scopeProgram) (L1 := WLbl.sl1) (L2 := WLbl.sl2)
    (cont := WLbl.sloop) (d := Ctr.c0) rfl rfl n bs o (wkey noCtr k 0 0)
  have e1 : wkey noCtr k 0 0 Ctr.c0 = [] := rfl
  rw [e1, List.append_nil, wkey_eq, wst_c0] at h
  exact h

/-- The verdict: the input must be exhausted, and then the flag decides. -/
theorem verdict_run (k : Nat ⊕ Nat) (f : Nat) (o : List Bool) :
    ∃ (c : TM2.Cfg alph WLbl St), RunsTo scopeProgram 2
        (cfg .start WLbl.fin [] o (wkey noCtr k f 0)) c ∧ Halted scopeProgram c ∧
      (accepts c = true ↔ 0 < f) := by
  have hfin := step_inputDone_nil (M := scopeProgram) WLbl.fin WLbl.verdict rfl .start o
    (wkey noCtr k f 0)
  match f with
  | 0 =>
    refine ⟨hlt .reject [] o (wkey noCtr k 0 0), ?_, halted_hlt _ _ _ _, ?_⟩
    · exact RunsTo.trans (RunsTo.one hfin)
        (RunsTo.one (step_flag_nil (M := scopeProgram) WLbl.verdict rfl .start [] o
          (wkey noCtr k 0 0) rfl))
    · rw [accepts_hlt]
      simp
  | m + 1 =>
    refine ⟨hlt .accept [] o (Function.update (wkey noCtr k (m + 1) 0) Ctr.flag
      (List.replicate m ())), ?_, halted_hlt _ _ _ _, ?_⟩
    · refine RunsTo.trans (RunsTo.one hfin) (RunsTo.one ?_)
      exact step_flag_cons (M := scopeProgram) WLbl.verdict rfl .start [] o (wkey noCtr k (m + 1) 0)
        (List.replicate m ()) (by rw [wkey_eq]; exact List.replicate_succ)
    · rw [accepts_hlt]
      simp

/-- Leftover input: the finish rejects. -/
theorem fin_reject (k : Nat ⊕ Nat) (f : Nat) (b : Bool) (bs o : List Bool) :
    RunsTo scopeProgram 1 (cfg .start WLbl.fin (b :: bs) o (wkey noCtr k f 0))
      (hlt .reject bs o (wkey noCtr k f 0)) :=
  RunsTo.one (step_inputDone_cons (M := scopeProgram) WLbl.fin WLbl.verdict rfl .start b bs o
    (wkey noCtr k f 0))

/-! ### The decision -/

theorem specList_sound (ss : List (Nat ⊕ Nat)) (bs rest : List Bool)
    (h : decListB specState bs = some (ss, rest)) :
    bs = encListB encStateB ss ++ rest :=
  (Grammar.fQStates_valid Grammar.readsQuery_self).sound ss bs rest h

theorem encListB_eq (ss : List (Nat ⊕ Nat)) :
    encListB encStateB ss = encNum ss.length ++ elemsBitsOf ss := rfl

theorem specScope_sound {bs : List Bool} {k : Nat ⊕ Nat} {ss : List (Nat ⊕ Nat)}
    {rest : List Bool} (h : specScope bs = some ((k, ss), rest)) :
    bs = encStateB k ++ (encNum ss.length ++ (elemsBitsOf ss ++ rest)) := by
  rw [specScope, prodSpec] at h
  cases hk : specState bs with
  | none => simp [hk] at h
  | some u =>
    simp only [hk] at h
    cases hl : decListB specState u.2 with
    | none => simp [hl] at h
    | some v =>
      simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hk1, hv1⟩, hrest⟩ := h
      subst hk1
      subst hv1
      subst hrest
      rw [specState_sound u.1 bs u.2 hk, specList_sound v.1 u.2 v.2 hl, encListB_eq,
        List.append_assoc]

theorem length_le_elemsBits (ss : List (Nat ⊕ Nat)) : ss.length ≤ (elemsBitsOf ss).length := by
  induction ss with
  | nil => simp [elemsBitsOf]
  | cons x xs ih =>
    rw [elemsBitsOf_cons, List.length_append, List.length_cons, length_encStateB]
    omega

theorem idx_le_elemsBits (ss : List (Nat ⊕ Nat)) :
    ∀ x ∈ ss, 2 * idxOf x + 4 ≤ (elemsBitsOf ss).length := by
  induction ss with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rw [elemsBitsOf_cons, List.length_append, length_encStateB]
    cases List.mem_cons.1 hx with
    | inl he => rw [he]; omega
    | inr hm => have := ih x hm; omega

theorem scanBoundG_le (kk L : Nat) (hk : kk ≤ L) :
    ∀ (is : List Nat), (∀ i ∈ is, i ≤ L) →
      scanBoundG kk is ≤ (is.length + 1) * (10 * L + 44) := by
  intro is
  induction is with
  | nil =>
    intro _
    rw [scanBoundG]
    simp only [List.length_nil, Nat.zero_add]
    omega
  | cons x xs ih =>
    intro hmem
    have hx : x ≤ L := hmem x (by simp)
    have hrest : ∀ y ∈ xs, y ≤ L := fun y hy => hmem y (by simp [hy])
    have hih := ih hrest
    rw [scanBoundG, itemBoundG, List.length_cons]
    have hA : (xs.length + 1 + 1) * (10 * L + 44)
        = (xs.length + 1) * (10 * L + 44) + (10 * L + 44) :=
      Nat.succ_mul (xs.length + 1) (10 * L + 44)
    omega

theorem scanBound_le (kk L : Nat) (hk : kk ≤ L) :
    ∀ (ss : List (Nat ⊕ Nat)), (∀ x ∈ ss, idxOf x ≤ L) →
      scanBound kk ss ≤ (ss.length + 1) * (10 * L + 44) := by
  intro ss
  induction ss with
  | nil =>
    intro _
    rw [scanBound]
    have : 1 * (10 * L + 44) = 10 * L + 44 := by rw [Nat.one_mul]
    simp only [List.length_nil, Nat.zero_add]
    omega
  | cons x xs ih =>
    intro hmem
    have hx : idxOf x ≤ L := hmem x (by simp)
    have hrest : ∀ y ∈ xs, idxOf y ≤ L := fun y hy => hmem y (by simp [hy])
    have hih := ih hrest
    rw [scanBound, itemBound, List.length_cons]
    have hA : (xs.length + 1 + 1) * (10 * L + 44)
        = (xs.length + 1) * (10 * L + 44) + (10 * L + 44) :=
      Nat.succ_mul (xs.length + 1) (10 * L + 44)
    omega

/-- **The validator decides the root-scope conjunct, on every bit string.** It halts within
`scopeBound` transitions — quadratic in the input length — and accepts **iff** the bits are a
complete encoding of a tagged index together with a list containing it. Malformed input fails
inside a field; a complete encoding whose index is absent fails at the verdict. -/
theorem scopeReader_decides (bs : List Bool) :
    ∃ (j : Nat) (c : TM2.Cfg alph WLbl St), j ≤ scopeBound bs.length ∧
      runSteps scopeProgram j (cfg .start WLbl.kt1 bs [] noCtr) = some c ∧
      Halted scopeProgram c ∧ (accepts c = true ↔ scopeOk bs = true) := by
  have hBig : (bs.length + 2) * 44 ≤ (bs.length + 2) * (10 * bs.length + 44) :=
    Nat.mul_le_mul_left _ (by omega)
  cases hk : specState bs with
  | none =>
    -- the key is malformed
    obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
      stateTally_fail (M := scopeProgram) (T1 := WLbl.kt1) (T2 := WLbl.kt2) (N1 := WLbl.kn1)
        (N2 := WLbl.kn2) (cont := WLbl.sl1) (dTag := Ctr.keyTag) (dNum := Ctr.key) rfl rfl
        rfl rfl bs hk [] noCtr
    refine ⟨j, hlt .reject bs' o' cs', ?_, hrun, halted_hlt _ _ _ _, ?_⟩
    · rw [scopeBound]
      omega
    · rw [accepts_hlt, scopeOk, specScope, prodSpec, hk]
      simp
  | some u =>
    have hkey : bs = encStateB u.1 ++ u.2 := specState_sound u.1 bs u.2 hk
    have hidxk : idxOf u.1 ≤ bs.length := by
      have h2 : (encStateB u.1).length ≤ bs.length := by
        rw [hkey, List.length_append]
        omega
      rw [length_encStateB] at h2
      omega
    have hu2 : u.2.length ≤ bs.length := by
      rw [hkey, List.length_append]
      omega
    have hkeyrun := key_run u.1 u.2 []
    rw [← hkey] at hkeyrun
    cases hn : specNum u.2 with
    | none =>
      have hnD : Stage.decNatBits u.2 = none := hn
      -- the list's length prefix is malformed
      obtain ⟨j, bs', o', cs', hj, hrun⟩ :=
        numCtr_fail (M := scopeProgram) (L1 := WLbl.sl1) (L2 := WLbl.sl2) (cont := WLbl.sloop)
          (d := Ctr.c0) rfl rfl u.2.length u.2 le_rfl hn ((encStateB u.1).reverse ++ [])
          (wkey noCtr u.1 0 0)
      refine ⟨2 * idxOf u.1 + 4 + j, hlt .reject bs' o' cs', ?_,
        RunsTo.trans hkeyrun hrun, halted_hlt _ _ _ _, ?_⟩
      · rw [scopeBound]
        omega
      · rw [accepts_hlt, scopeOk, specScope, prodSpec, hk]
        simp [decListB, hnD]
    | some v =>
      have hnD : Stage.decNatBits u.2 = some v := hn
      have hnum : u.2 = encNum v.1 ++ v.2 := Grammar.specNum_sound u.2 v.1 v.2 hn
      have hv2 : v.2.length ≤ bs.length := by
        rw [hnum, List.length_append] at hu2
        omega
      have hvn : v.1 ≤ bs.length := by
        have h2 : (encNum v.1).length ≤ u.2.length := by
          rw [hnum, List.length_append]
          omega
        rw [Grammar.length_encNum] at h2
        omega
      have hpre := prefix_run u.1 v.1 v.2 ((encStateB u.1).reverse ++ [])
      rw [← hnum] at hpre
      cases hc : decCountB specState v.1 v.2 with
      | none =>
        -- an item is malformed
        obtain ⟨j, bs', o', cs', hj, hrun⟩ := scan_fail u.1 bs.length hidxk v.1 v.2 hv2 hc
          ((encNum v.1).reverse ++ ((encStateB u.1).reverse ++ [])) 0
        refine ⟨2 * idxOf u.1 + 4 + (2 * v.1 + 2) + j, hlt .reject bs' o' cs', ?_,
          RunsTo.trans (RunsTo.trans hkeyrun hpre) hrun, halted_hlt _ _ _ _, ?_⟩
        · have hmul : (v.1 + 1) * (10 * bs.length + 44)
              ≤ (bs.length + 1) * (10 * bs.length + 44) :=
            Nat.mul_le_mul_right _ (by omega)
          have hA : (bs.length + 2) * (10 * bs.length + 44)
              = (bs.length + 1) * (10 * bs.length + 44) + (10 * bs.length + 44) :=
            Nat.succ_mul (bs.length + 1) (10 * bs.length + 44)
          rw [scopeBound]
          omega
        · rw [accepts_hlt, scopeOk, specScope, prodSpec, hk]
          simp [decListB, hnD, hc]
      | some w =>
        -- the whole input parses
        have hlenw : w.1.length = v.1 := Grammar.decCountB_length specState v.1 v.2 w.1 w.2 hc
        have hitems : v.2 = elemsBitsOf w.1 ++ w.2 := by
          have h := Grammar.decCountB_sound specState encStateB
            (fun a bs' rest' hh => specState_sound a bs' rest' hh) v.1 v.2 w.1 w.2 hc
          rw [elemsBitsOf]
          exact h
        have hmemidx : ∀ x ∈ w.1, idxOf x ≤ bs.length := by
          intro x hx
          have h1 := idx_le_elemsBits w.1 x hx
          have h2 : (elemsBitsOf w.1).length ≤ bs.length := by
            rw [hitems, List.length_append] at hv2
            omega
          omega
        have hlen1 : w.1.length ≤ bs.length := by
          have h1 := length_le_elemsBits w.1
          have h2 : (elemsBitsOf w.1).length ≤ bs.length := by
            rw [hitems, List.length_append] at hv2
            omega
          omega
        obtain ⟨j3, hj3, hrun3⟩ := scan_run u.1 w.1 w.2
          ((encNum v.1).reverse ++ ((encStateB u.1).reverse ++ [])) 0
        have hsb := scanBound_le (idxOf u.1) bs.length hidxk w.1 hmemidx
        have hscan : RunsTo scopeProgram j3
            (cfg .start WLbl.sloop v.2 ((encNum v.1).reverse ++ ((encStateB u.1).reverse ++ []))
              (wkey noCtr u.1 0 v.1))
            (cfg .start WLbl.fin w.2
              ((elemsBitsOf w.1).reverse ++ ((encNum v.1).reverse
                ++ ((encStateB u.1).reverse ++ []))) (wkey noCtr u.1 (0 + countMatches u.1 w.1) 0)) := by
          rw [hitems]
          rw [hlenw] at hrun3
          exact hrun3
        have hspec : specScope bs = some ((u.1, w.1), w.2) := by
          rw [specScope, prodSpec, hk]
          simp only [decListB, hnD, hc]
        have hmul : (w.1.length + 1) * (10 * bs.length + 44)
            ≤ (bs.length + 1) * (10 * bs.length + 44) :=
          Nat.mul_le_mul_right _ (by omega)
        have hA : (bs.length + 2) * (10 * bs.length + 44)
            = (bs.length + 1) * (10 * bs.length + 44) + (10 * bs.length + 44) :=
          Nat.succ_mul (bs.length + 1) (10 * bs.length + 44)
        match hrest : w.2 with
        | [] =>
          obtain ⟨c, hvr, hvh, hviff⟩ := verdict_run u.1 (0 + countMatches u.1 w.1)
            ((elemsBitsOf w.1).reverse ++ ((encNum v.1).reverse
              ++ ((encStateB u.1).reverse ++ [])))
          refine ⟨2 * idxOf u.1 + 4 + (2 * v.1 + 2) + j3 + 2, c, ?_,
            RunsTo.trans (RunsTo.trans (RunsTo.trans hkeyrun hpre) hscan) ?_, hvh, ?_⟩
          · rw [scopeBound]
            omega
          · rw [hrest]
            exact hvr
          · rw [hviff, scopeOk, hspec, hrest]
            simp only [Nat.zero_add, decide_eq_true_iff]
            exact countMatches_pos_iff u.1 w.1
        | b :: rest =>
          refine ⟨2 * idxOf u.1 + 4 + (2 * v.1 + 2) + j3 + 1,
            hlt .reject rest ((elemsBitsOf w.1).reverse ++ ((encNum v.1).reverse
              ++ ((encStateB u.1).reverse ++ []))) (wkey noCtr u.1 (0 + countMatches u.1 w.1) 0), ?_,
            RunsTo.trans (RunsTo.trans (RunsTo.trans hkeyrun hpre) hscan) ?_,
            halted_hlt _ _ _ _, ?_⟩
          · rw [scopeBound]
            omega
          · rw [hrest]
            exact fin_reject u.1 (0 + countMatches u.1 w.1) b rest _
          · rw [accepts_hlt, scopeOk, hspec, hrest]
            simp

/-- **The decoder's continuation.** Any machine that reads the query and runs `restoreStmt` at
the finish label reaches `cont` with the input restored, the output stack empty and every
counter empty, in `costQueryB t + |bits| + 1` transitions. -/
theorem query_restore {M : Grammar.QLbl → TM2.Stmt alph Grammar.QLbl St}
    {cont : Grammar.QLbl} (hM : Grammar.ReadsQuery M)
    (hdone : M Grammar.QLbl.done = restoreStmt Grammar.QLbl.done cont) {bs : List Bool}
    {t : Grammar.QueryTuple} (h : Grammar.specQuery bs = some (t, [])) :
    RunsTo M (Grammar.costQueryB t + (bs.length + 1))
      (cfg .start (Grammar.QLbl.lst Grammar.ListSite.states Grammar.LPos.l1) bs [] noCtr)
      (cfg .start cont bs [] noCtr) := by
  have h1 := Grammar.queryReader_hook hM h
  have h2 := restore_run (M := M) (L := Grammar.QLbl.done) (cont := cont) hdone bs.reverse
    .start [] noCtr
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h2
  exact RunsTo.trans h1 h2

/-! ## The top level

The key is read and tallied, the list's length prefix loads the loop counter, the scan runs,
and the verdict is the flag — provided the input was exhausted. -/

/-! ## Linking the decoder to a second traversal

`restoreStmt` placed at the query decoder's finish label moves the echoed encoding back onto
the input stack, in its original order — so a machine that reads the query continues into a
*validating* traversal of the same bits, with every counter empty. -/

end Framed

end Silmaril.Proofs.Computability.Pds.Work
