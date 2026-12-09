module

public import Silmaril.Computability.Pds.ListStage.Defs
public import Silmaril.Proofs.Computability.Pds.Stage

public section

namespace Silmaril.Proofs.Computability.Pds.ListStage

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.ListStage
open Turing

/-! ## Label lifting, with a run simulation

A lifted run is a run of the big program, step for step. -/

section Lift

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ Λ' σ : Type}

theorem stepAux_relabel (f : Λ → Λ') : ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)),
    TM2.stepAux (Stmt.relabel f q) v S = Cfg.mapLabel f (TM2.stepAux q v S) := by
  intro q
  induction q with
  | push k g q ih => intro v S; simp only [Stmt.relabel, TM2.stepAux]; exact ih _ _
  | peek k g q ih => intro v S; simp only [Stmt.relabel, TM2.stepAux]; exact ih _ _
  | pop k g q ih => intro v S; simp only [Stmt.relabel, TM2.stepAux]; exact ih _ _
  | load a q ih => intro v S; simp only [Stmt.relabel, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S
    simp only [Stmt.relabel, TM2.stepAux]
    cases hp : p v with
    | false => simpa [hp] using ih₂ v S
    | true => simpa [hp] using ih₁ v S
  | goto g => intro v S; rfl
  | halt => intro v S; rfl

/-- **One lifted transition.** -/
theorem step_relabel {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ} {f : Λ → Λ'}
    (hM : Extends M M' f) (c : TM2.Cfg Γ Λ σ) :
    TM2.step M' (Cfg.mapLabel f c) = (TM2.step M c).map (Cfg.mapLabel f) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l =>
    show some (TM2.stepAux (M' (f l)) v S) = _
    rw [hM l, stepAux_relabel]
    rfl

/-- **A lifted run is a run, step for step**: embedding a stage into a larger machine costs
no transitions. -/
theorem runSteps_relabel {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ} {f : Λ → Λ'}
    (hM : Extends M M' f) : ∀ (k : Nat) (c : TM2.Cfg Γ Λ σ),
      runSteps M' k (Cfg.mapLabel f c) = (runSteps M k c).map (Cfg.mapLabel f) := by
  intro k
  induction k with
  | zero => intro c; rfl
  | succ k ih =>
    intro c
    rw [runSteps_succ, runSteps_succ, step_relabel hM]
    cases hs : TM2.step M c with
    | none => simp 
    | some d => simp only [Option.map_some, Option.bind_some]; exact ih d

/-- **Lifted runs compose**, with the same counts: `RunsTo` transfers. -/
theorem RunsTo_relabel {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ} {f : Λ → Λ'}
    (hM : Extends M M' f) {k : Nat} {c c' : TM2.Cfg Γ Λ σ} (h : RunsTo M k c c') :
    RunsTo M' k (Cfg.mapLabel f c) (Cfg.mapLabel f c') := by
  rw [RunsTo, runSteps_relabel hM, h]
  rfl

end Lift

/-! ## The three stacks -/

theorem upd_inp (bs bs' : List Bool) (o : List OutSym) (c : List Unit) :
    Function.update (stk3 bs o c) Stk.inp bs' = stk3 bs' o c := by
  funext k
  cases k
  · show (if h : Stk.inp = Stk.inp then _ else _) = _
    simp [stk3]
  · show (if h : Stk.out = Stk.inp then _ else _) = _
    simp [stk3]
  · show (if h : Stk.cnt = Stk.inp then _ else _) = _
    simp [stk3]

theorem upd_out (bs : List Bool) (o o' : List OutSym) (c : List Unit) :
    Function.update (stk3 bs o c) Stk.out o' = stk3 bs o' c := by
  funext k
  cases k
  · show (if h : Stk.inp = Stk.out then _ else _) = _
    simp [stk3]
  · show (if h : Stk.out = Stk.out then _ else _) = _
    simp [stk3]
  · show (if h : Stk.cnt = Stk.out then _ else _) = _
    simp [stk3]

theorem upd_cnt (bs : List Bool) (o : List OutSym) (c c' : List Unit) :
    Function.update (stk3 bs o c) Stk.cnt c' = stk3 bs o c' := by
  funext k
  cases k
  · show (if h : Stk.inp = Stk.cnt then _ else _) = _
    simp [stk3]
  · show (if h : Stk.out = Stk.cnt then _ else _) = _
    simp [stk3]
  · show (if h : Stk.cnt = Stk.cnt then _ else _) = _
    simp [stk3]

/-! ## The shared builders' transitions

Proved once for `numFirst` and `numSecond`, then instantiated for the length prefix and for
the elements. -/

theorem step_numFirst_cons (L next : Lbl) (hL : listProgram L = numFirst next) (s : St)
    (b : Bool) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg s L (b :: bs) o c) = some (cfg (.got b) next bs o c) := by
  show some (TM2.stepAux (listProgram L) s (stk3 (b :: bs) o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some next) (St.got b)
      (Function.update (stk3 (b :: bs) o c) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_numFirst_nil (L next : Lbl) (hL : listProgram L = numFirst next) (s : St)
    (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg s L [] o c) = some (hlt .reject [] o c) := by
  show some (TM2.stepAux (listProgram L) s (stk3 [] o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stk3 ([] : List Bool) o c) Stk.inp [])) = _
  rw [upd_inp]
  rfl

theorem step_numSecond_unit_cnt (L again : Lbl)
    (hL : listProgram L = numSecond .cnt () again (TM2.Stmt.goto fun _ => .loop))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got false) L (false :: bs) o c)
      = some (cfg .start again bs o (() :: c)) := by
  show some (TM2.stepAux (listProgram L) (St.got false) (stk3 (false :: bs) o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some again) St.start
      (Function.update (Function.update (stk3 (false :: bs) o c) Stk.inp bs)
        Stk.cnt (() :: c))) = _
  rw [upd_inp, upd_cnt]
  rfl

theorem step_numSecond_term_cnt (L again : Lbl)
    (hL : listProgram L = numSecond .cnt () again (TM2.Stmt.goto fun _ => .loop))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got false) L (true :: bs) o c)
      = some (cfg .term .loop bs o c) := by
  show some (TM2.stepAux (listProgram L) (St.got false) (stk3 (true :: bs) o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some Lbl.loop) St.term
      (Function.update (stk3 (true :: bs) o c) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_numSecond_unit_out (L again : Lbl)
    (hL : listProgram L = numSecond .out .tick again
      (TM2.Stmt.push .out (fun _ => OutSym.sep) (TM2.Stmt.goto fun _ => .loop)))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got false) L (false :: bs) o c)
      = some (cfg .start again bs (.tick :: o) c) := by
  show some (TM2.stepAux (listProgram L) (St.got false) (stk3 (false :: bs) o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some again) St.start
      (Function.update (Function.update (stk3 (false :: bs) o c) Stk.inp bs)
        Stk.out (OutSym.tick :: o))) = _
  rw [upd_inp, upd_out]
  rfl

theorem step_numSecond_term_out (L again : Lbl)
    (hL : listProgram L = numSecond .out .tick again
      (TM2.Stmt.push .out (fun _ => OutSym.sep) (TM2.Stmt.goto fun _ => .loop)))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got false) L (true :: bs) o c)
      = some (cfg .term .loop bs (.sep :: o) c) := by
  show some (TM2.stepAux (listProgram L) (St.got false) (stk3 (true :: bs) o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some Lbl.loop) St.term
      (Function.update (Function.update (stk3 (true :: bs) o c) Stk.inp bs)
        Stk.out (OutSym.sep :: o))) = _
  rw [upd_inp, upd_out]
  rfl

/-! ## The counted loop's transitions -/

theorem step_loop_cons' (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg s .loop bs o (() :: c))
      = some (cfg .start .el1 bs o c) := by
  show some (TM2.stepAux (listProgram .loop) s (stk3 bs o (() :: c))) = _
  show some (TM2.Cfg.mk (some Lbl.el1) St.start
      (Function.update (stk3 bs o (() :: c)) Stk.cnt c)) = _
  rw [upd_cnt]
  rfl

theorem step_loop_nil' (s : St) (bs : List Bool) (o : List OutSym) :
    TM2.step listProgram (cfg s .loop bs o [])
      = some (hlt .accept bs o []) := by
  show some (TM2.stepAux (listProgram .loop) s (stk3 bs o [])) = _
  show some (TM2.Cfg.mk none St.accept
      (Function.update (stk3 bs o ([] : List Unit)) Stk.cnt [])) = _
  rw [upd_cnt]
  rfl

theorem step_loop_cons (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg .term .loop bs o (() :: c))
      = some (cfg .start .el1 bs o c) := step_loop_cons' .term bs o c

theorem step_loop_nil (bs : List Bool) (o : List OutSym) :
    TM2.step listProgram (cfg .term .loop bs o []) = some (hlt .accept bs o []) :=
  step_loop_nil' .term bs o

theorem halted_hlt (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    Halted listProgram (hlt s bs o c) := by
  simp [Halted, hlt, TM2.step]

theorem accepts_hlt (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    accepts (hlt s bs o c) = (s == St.accept) := rfl

/-! ## The stages: a number read into a work stack, and into the output stack

The same construction, instantiated for the length prefix and for an element. -/

theorem numBits_eq (m : Nat) :
    numBits m = tokensBits (List.replicate m Tok.u) ++ [false, true] := by
  rw [numBits, encNat]
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : List.replicate (m + 1) Tok.u ++ [Tok.s]
        = Tok.u :: (List.replicate m Tok.u ++ [Tok.s]) := by
      simp [List.replicate_succ]
    have h2 : List.replicate (m + 1) Tok.u = Tok.u :: List.replicate m Tok.u := by
      simp [List.replicate_succ]
    rw [h1, h2]
    simp only [tokensBits, List.flatMap_cons, tokenBits, List.cons_append, List.nil_append]
    simp only [tokensBits] at ih
    rw [ih]

/-- **The length prefix's units**: exactly two transitions each, one work tick each, back at
the loop's first label. -/
theorem len_ticks : ∀ (m : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit),
    RunsTo listProgram (2 * m)
      (cfg .start .len1 (tokensBits (List.replicate m Tok.u) ++ bs) o c)
      (cfg .start .len1 bs o (List.replicate m () ++ c)) := by
  intro m
  induction m with
  | zero =>
    intro bs o c
    simpa [tokensBits] using RunsTo.refl listProgram (cfg .start .len1 bs o c)
  | succ m ih =>
    intro bs o c
    have hbits : tokensBits (List.replicate (m + 1) Tok.u) ++ bs
        = false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs) := by
      simp [tokensBits, List.replicate_succ, tokenBits]
    have hone : RunsTo listProgram 2
        (cfg .start .len1 (false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs)) o c)
        (cfg .start .len1 (tokensBits (List.replicate m Tok.u) ++ bs) o (() :: c)) :=
      RunsTo.trans (RunsTo.one (step_numFirst_cons .len1 .len2 rfl .start false _ o c))
        (RunsTo.one (step_numSecond_unit_cnt .len2 .len1 rfl _ o c))
    have hunits : List.replicate m () ++ (() :: c) = List.replicate (m + 1) () ++ c :=
      Machine.unit_list_eq _ _ (by
        simp only [List.length_append, List.length_replicate, List.length_cons]
        omega)
    rw [hbits, show 2 * (m + 1) = 2 + 2 * m from by omega, ← hunits]
    exact RunsTo.trans hone (ih bs o (() :: c))

/-- **The length prefix**: exactly `2 * n + 2` transitions, `n` work ticks, at the loop. -/
theorem len_prefix (n : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    RunsTo listProgram (2 * n + 2) (cfg .start .len1 (numBits n ++ bs) o c)
      (cfg .term .loop bs o (List.replicate n () ++ c)) := by
  rw [numBits_eq, List.append_assoc]
  refine RunsTo.trans (len_ticks n ([false, true] ++ bs) o c) ?_
  exact RunsTo.trans (RunsTo.one (step_numFirst_cons .len1 .len2 rfl .start false _ o _))
    (RunsTo.one (step_numSecond_term_cnt .len2 .len1 rfl bs o _))

/-- **An element's units**: exactly two transitions each, one output tick each. -/
theorem el_ticks : ∀ (m : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit),
    RunsTo listProgram (2 * m)
      (cfg .start .el1 (tokensBits (List.replicate m Tok.u) ++ bs) o c)
      (cfg .start .el1 bs (List.replicate m OutSym.tick ++ o) c) := by
  intro m
  induction m with
  | zero =>
    intro bs o c
    simpa [tokensBits] using RunsTo.refl listProgram (cfg .start .el1 bs o c)
  | succ m ih =>
    intro bs o c
    have hbits : tokensBits (List.replicate (m + 1) Tok.u) ++ bs
        = false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs) := by
      simp [tokensBits, List.replicate_succ, tokenBits]
    have hone : RunsTo listProgram 2
        (cfg .start .el1 (false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs)) o c)
        (cfg .start .el1 (tokensBits (List.replicate m Tok.u) ++ bs) (OutSym.tick :: o) c) :=
      RunsTo.trans (RunsTo.one (step_numFirst_cons .el1 .el2 rfl .start false _ o c))
        (RunsTo.one (step_numSecond_unit_out .el2 .el1 rfl _ o c))
    have houts : List.replicate m OutSym.tick ++ (OutSym.tick :: o)
        = List.replicate (m + 1) OutSym.tick ++ o := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [hbits, show 2 * (m + 1) = 2 + 2 * m from by omega, ← houts]
    exact RunsTo.trans hone (ih bs (OutSym.tick :: o) c)

/-- **One element**: exactly `2 * m + 2` transitions, `m` ticks and a separator, back at the
loop. -/
theorem el_one (m : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    RunsTo listProgram (2 * m + 2) (cfg .start .el1 (numBits m ++ bs) o c)
      (cfg .term .loop bs (OutSym.sep :: (List.replicate m OutSym.tick ++ o)) c) := by
  rw [numBits_eq, List.append_assoc]
  refine RunsTo.trans (el_ticks m ([false, true] ++ bs) o c) ?_
  exact RunsTo.trans (RunsTo.one (step_numFirst_cons .el1 .el2 rfl .start false _ _ c))
    (RunsTo.one (step_numSecond_term_out .el2 .el1 rfl bs _ c))

/-- **The counted loop**: one work tick per element, the elements' numbers framed on the
output stack, the suffix preserved — and the exact transition count. -/
theorem elems_run : ∀ (ms : List Nat) (bs : List Bool) (o : List OutSym) (c : List Unit),
    RunsTo listProgram (elemsCost ms)
      (cfg .term .loop (elemsBits ms ++ bs) o (List.replicate ms.length () ++ c))
      (cfg .term .loop bs (framed ms ++ o) c) := by
  intro ms
  induction ms with
  | nil =>
    intro bs o c
    simpa [elemsBits, elemsCost, framed] using
      RunsTo.refl listProgram (cfg .term .loop bs o c)
  | cons m ms ih =>
    intro bs o c
    have hbits : elemsBits (m :: ms) ++ bs = numBits m ++ (elemsBits ms ++ bs) := by
      rw [elemsBits, List.append_assoc]
    have hcnt : List.replicate (m :: ms).length () ++ c
        = () :: (List.replicate ms.length () ++ c) := by
      simp only [List.length_cons, List.replicate_succ, List.cons_append]
    have hstep : RunsTo listProgram 1
        (cfg .term .loop (numBits m ++ (elemsBits ms ++ bs)) o
          (() :: (List.replicate ms.length () ++ c)))
        (cfg .start .el1 (numBits m ++ (elemsBits ms ++ bs)) o
          (List.replicate ms.length () ++ c)) :=
      RunsTo.one (step_loop_cons _ o _)
    have hel := el_one m (elemsBits ms ++ bs) o (List.replicate ms.length () ++ c)
    have hrest := ih bs (OutSym.sep :: (List.replicate m OutSym.tick ++ o)) c
    have hframe : framed ms ++ (OutSym.sep :: (List.replicate m OutSym.tick ++ o))
        = framed (m :: ms) ++ o := by
      rw [framed, List.append_assoc]
      rfl
    have hcost : elemsCost (m :: ms) = 1 + (2 * m + 2 + elemsCost ms) := by
      rw [elemsCost, elemCost]
      omega
    rw [hbits, hcnt, hcost, ← hframe]
    exact RunsTo.trans hstep (RunsTo.trans hel hrest)

/-- **The whole field**: the length prefix, the counted loop over the elements, and the final
loop step that accepts — at exactly `listCost ms` transitions, with the framed output and the
suffix preserved. -/
theorem listReader_run (ms : List Nat) (bs : List Bool) (o : List OutSym) :
    RunsTo listProgram (listCost ms)
      (cfg .start .len1 (numBits ms.length ++ (elemsBits ms ++ bs)) o [])
      (hlt .accept bs (framed ms ++ o) []) := by
  have h1 := len_prefix ms.length (elemsBits ms ++ bs) o []
  have h2 := elems_run ms bs o []
  have h3 : RunsTo listProgram 1 (cfg .term .loop bs (framed ms ++ o) [])
      (hlt .accept bs (framed ms ++ o) []) := RunsTo.one (step_loop_nil bs _)
  rw [show listCost ms = 2 * ms.length + 2 + elemsCost ms + 1 from rfl]
  refine RunsTo.trans (RunsTo.trans h1 ?_) h3
  simpa using h2

/-! ## The specification, and what it says about the input -/

theorem decNatBits_sound : ∀ (k : Nat) (bs : List Bool), bs.length ≤ k →
    ∀ (n : Nat) (rest : List Bool), Stage.decNatBits bs = some (n, rest) →
      bs = numBits n ++ rest := by
  intro k
  induction k with
  | zero =>
    intro bs hlen n rest h
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    simp [Stage.decNatBits] at h
  | succ k ih =>
    intro bs hlen n rest h
    match bs with
    | [] => simp [Stage.decNatBits] at h
    | [b] => simp [Stage.decNatBits] at h
    | false :: false :: bs' =>
      rw [Stage.decNatBits] at h
      cases hd : Stage.decNatBits bs' with
      | none => rw [hd] at h; simp at h
      | some p =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hn, hrest⟩ := h
        subst hrest
        subst hn
        have hlen' : bs'.length ≤ k := by
          simp only [List.length_cons] at hlen; omega
        rw [ih bs' hlen' p.1 p.2 hd, numBits_eq, numBits_eq]
        simp [tokensBits, List.replicate_succ, tokenBits]
    | false :: true :: bs' =>
      rw [Stage.decNatBits] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hn, hrest⟩ := h
      subst hn
      subst hrest
      simp [numBits_eq, tokensBits]
    | true :: b :: bs' => simp [Stage.decNatBits] at h

theorem decCountBits_sound : ∀ (n : Nat) (bs : List Bool) (ms : List Nat)
    (rest : List Bool), decCountBits n bs = some (ms, rest) →
      bs = elemsBits ms ++ rest ∧ ms.length = n := by
  intro n
  induction n with
  | zero =>
    intro bs ms rest h
    rw [decCountBits] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hms, hrest⟩ := h
    subst hms
    subst hrest
    exact ⟨by simp [elemsBits], rfl⟩
  | succ n ih =>
    intro bs ms rest h
    rw [decCountBits] at h
    cases hd : Stage.decNatBits bs with
    | none => simp [hd] at h
    | some p =>
      simp only [hd] at h
      cases hc : decCountBits n p.2 with
      | none => simp [hc] at h
      | some q =>
        simp only [hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hms, hrest⟩ := h
        subst hms
        subst hrest
        obtain ⟨hbs, hlen⟩ := ih p.2 q.1 q.2 hc
        refine ⟨?_, by simp [hlen]⟩
        rw [decNatBits_sound bs.length bs le_rfl p.1 p.2 hd, hbs, elemsBits,
          List.append_assoc]

theorem decListBits_sound {bs : List Bool} {ms : List Nat} {rest : List Bool}
    (h : decListBits bs = some (ms, rest)) :
    bs = numBits ms.length ++ (elemsBits ms ++ rest) := by
  rw [decListBits] at h
  cases hd : Stage.decNatBits bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd] at h
    obtain ⟨hbs, hlen⟩ := decCountBits_sound p.1 p.2 ms rest h
    rw [decNatBits_sound bs.length bs le_rfl p.1 p.2 hd, hbs, hlen]

/-- **Correctness against the specification**: on a well-formed field the machine accepts at
exactly `listCost ms` transitions, with the elements framed on the output stack and the
suffix left on the input stack. -/
theorem listReader_success {bs : List Bool} {ms : List Nat} {rest : List Bool}
    (h : decListBits bs = some (ms, rest)) :
    runSteps listProgram (listCost ms) (cfg .start .len1 bs [] [])
      = some (hlt .accept rest (framed ms) []) := by
  rw [decListBits_sound h]
  have h2 : RunsTo listProgram (listCost ms)
      (cfg .start .len1 (numBits ms.length ++ (elemsBits ms ++ rest)) [] [])
      (hlt .accept rest (framed ms) []) := by
    simpa using listReader_run ms rest []
  exact h2

/-! ## The specification is the encoded list decoder -/

theorem decCountBits_tokensBits : ∀ (n : Nat) (ts : List Tok),
    decCountBits n (tokensBits ts)
      = (Encode.decCount Encode.decNat n ts).map fun p => (p.1, tokensBits p.2) := by
  intro n
  induction n with
  | zero => intro ts; rfl
  | succ n ih =>
    intro ts
    rw [decCountBits, Encode.decCount, Stage.decNatBits_tokensBits]
    cases hd : Encode.decNat ts with
    | none => simp 
    | some p =>
      simp only [Option.map_some]
      rw [ih p.2]
      cases hc : Encode.decCount Encode.decNat n p.2 with
      | none => simp 
      | some q => simp 

/-- **The bit-level field decoder is `Encode.decListWith Encode.decNat`**, through the
coding: the same numbers, the remainder re-encoded. -/
theorem decListBits_tokensBits (ts : List Tok) :
    decListBits (tokensBits ts)
      = (Encode.decListWith Encode.decNat ts).map fun p => (p.1, tokensBits p.2) := by
  rw [decListBits, Encode.decListWith, Stage.decNatBits_tokensBits]
  cases hd : Encode.decNat ts with
  | none => simp 
  | some p => simp only [Option.map_some]; exact decCountBits_tokensBits p.1 p.2

/-! ## Rejection, and halting on every input

The transitions that reject: a missing partner bit, and a first bit that is not `false`. -/

theorem step_numSecond_nil_cnt (b : Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got b) .len2 [] o c) = some (hlt .reject [] o c) := by
  cases b with
  | false =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stk3 ([] : List Bool) o c) Stk.inp [])) = _
    rw [upd_inp]
    rfl
  | true =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stk3 ([] : List Bool) o c) Stk.inp [])) = _
    rw [upd_inp]
    rfl

theorem step_numSecond_bad_cnt (b : Bool) (bs : List Bool) (o : List OutSym)
    (c : List Unit) :
    TM2.step listProgram (cfg (.got true) .len2 (b :: bs) o c)
      = some (hlt .reject bs o c) := by
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stk3 (b :: bs) o c) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

theorem step_numSecond_nil_out (b : Bool) (o : List OutSym) (c : List Unit) :
    TM2.step listProgram (cfg (.got b) .el2 [] o c) = some (hlt .reject [] o c) := by
  cases b with
  | false =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stk3 ([] : List Bool) o c) Stk.inp [])) = _
    rw [upd_inp]
    rfl
  | true =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stk3 ([] : List Bool) o c) Stk.inp [])) = _
    rw [upd_inp]
    rfl

theorem step_numSecond_bad_out (b : Bool) (bs : List Bool) (o : List OutSym)
    (c : List Unit) :
    TM2.step listProgram (cfg (.got true) .el2 (b :: bs) o c)
      = some (hlt .reject bs o c) := by
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stk3 (b :: bs) o c) Stk.inp bs)) = _
  rw [upd_inp]
  rfl

/-- **The machine halts on every input**, within four transitions per input bit plus two per
work tick plus one: every transition either halts or decreases that quantity by at least two.
The invariant is that the second-bit labels are only entered with a bit in hand, which is how
the first-bit labels leave them. -/
theorem halts_from : ∀ (n : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit)
    (s : St) (L : Lbl), (L = .len2 ∨ L = .el2 → ∃ b, s = .got b) →
    4 * bs.length + 2 * c.length ≤ n →
    ∃ (k : Nat) (s' : St) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      k ≤ n + 1 ∧ runSteps listProgram k (cfg s L bs o c) = some (hlt s' bs' o' c') := by
  intro n
  induction n with
  | zero =>
    intro bs o c s L hinv hmeas
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : c = [] := List.length_eq_zero_iff.1 (by omega)
    cases L with
    | len1 =>
      exact ⟨1, _, _, _, _, le_rfl,
        RunsTo.one (step_numFirst_nil .len1 .len2 rfl s o [])⟩
    | len2 =>
      obtain ⟨b, rfl⟩ := hinv (Or.inl rfl)
      exact ⟨1, _, _, _, _, le_rfl, RunsTo.one (step_numSecond_nil_cnt b o [])⟩
    | loop => exact ⟨1, _, _, _, _, le_rfl, RunsTo.one (step_loop_nil' s [] o)⟩
    | el1 =>
      exact ⟨1, _, _, _, _, le_rfl,
        RunsTo.one (step_numFirst_nil .el1 .el2 rfl s o [])⟩
    | el2 =>
      obtain ⟨b, rfl⟩ := hinv (Or.inr rfl)
      exact ⟨1, _, _, _, _, le_rfl, RunsTo.one (step_numSecond_nil_out b o [])⟩
  | succ n ih =>
    intro bs o c s L hinv hmeas
    cases L with
    | len1 =>
      cases bs with
      | nil =>
        exact ⟨1, _, _, _, _, by omega,
          RunsTo.one (step_numFirst_nil .len1 .len2 rfl s o c)⟩
      | cons b bs' =>
        obtain ⟨k, s', bs'', o', c', hk, hrun⟩ := ih bs' o c (.got b) .len2
          (fun _ => ⟨b, rfl⟩) (by simp only [List.length_cons] at hmeas; omega)
        exact ⟨1 + k, s', bs'', o', c', by omega,
          RunsTo.trans (RunsTo.one (step_numFirst_cons .len1 .len2 rfl s b bs' o c)) hrun⟩
    | len2 =>
      obtain ⟨b, rfl⟩ := hinv (Or.inl rfl)
      cases b with
      | false =>
        cases bs with
        | nil => exact ⟨1, _, _, _, _, by omega, RunsTo.one (step_numSecond_nil_cnt false o c)⟩
        | cons b' bs' =>
          cases b' with
          | false =>
            obtain ⟨k, s', bs'', o', c', hk, hrun⟩ := ih bs' o (() :: c) .start .len1
              (by simp) (by
                simp only [List.length_cons] at hmeas ⊢
                omega)
            exact ⟨1 + k, s', bs'', o', c', by omega,
              RunsTo.trans (RunsTo.one (step_numSecond_unit_cnt .len2 .len1 rfl bs' o c))
                hrun⟩
          | true =>
            obtain ⟨k, s', bs'', o', c', hk, hrun⟩ := ih bs' o c .term .loop (by simp) (by
              simp only [List.length_cons] at hmeas
              omega)
            exact ⟨1 + k, s', bs'', o', c', by omega,
              RunsTo.trans (RunsTo.one (step_numSecond_term_cnt .len2 .len1 rfl bs' o c))
                hrun⟩
      | true =>
        cases bs with
        | nil => exact ⟨1, _, _, _, _, by omega, RunsTo.one (step_numSecond_nil_cnt true o c)⟩
        | cons b' bs' =>
          exact ⟨1, _, _, _, _, by omega, RunsTo.one (step_numSecond_bad_cnt b' bs' o c)⟩
    | loop =>
      cases c with
      | nil => exact ⟨1, _, _, _, _, by omega, RunsTo.one (step_loop_nil' s bs o)⟩
      | cons u c' =>
        obtain rfl : u = () := rfl
        obtain ⟨k, s', bs'', o', c'', hk, hrun⟩ := ih bs o c' .start .el1 (by simp) (by
          simp only [List.length_cons] at hmeas
          omega)
        exact ⟨1 + k, s', bs'', o', c'', by omega,
          RunsTo.trans (RunsTo.one (step_loop_cons' s bs o c')) hrun⟩
    | el1 =>
      cases bs with
      | nil =>
        exact ⟨1, _, _, _, _, by omega,
          RunsTo.one (step_numFirst_nil .el1 .el2 rfl s o c)⟩
      | cons b bs' =>
        obtain ⟨k, s', bs'', o', c', hk, hrun⟩ := ih bs' o c (.got b) .el2
          (fun _ => ⟨b, rfl⟩) (by simp only [List.length_cons] at hmeas; omega)
        exact ⟨1 + k, s', bs'', o', c', by omega,
          RunsTo.trans (RunsTo.one (step_numFirst_cons .el1 .el2 rfl s b bs' o c)) hrun⟩
    | el2 =>
      obtain ⟨b, rfl⟩ := hinv (Or.inr rfl)
      cases b with
      | false =>
        cases bs with
        | nil => exact ⟨1, _, _, _, _, by omega, RunsTo.one (step_numSecond_nil_out false o c)⟩
        | cons b' bs' =>
          cases b' with
          | false =>
            obtain ⟨k, s', bs'', o', c', hk, hrun⟩ := ih bs' (OutSym.tick :: o) c .start .el1
              (by simp) (by
                simp only [List.length_cons] at hmeas
                omega)
            exact ⟨1 + k, s', bs'', o', c', by omega,
              RunsTo.trans (RunsTo.one (step_numSecond_unit_out .el2 .el1 rfl bs' o c)) hrun⟩
          | true =>
            obtain ⟨k, s', bs'', o', c', hk, hrun⟩ := ih bs' (OutSym.sep :: o) c .term .loop
              (by simp) (by
                simp only [List.length_cons] at hmeas
                omega)
            exact ⟨1 + k, s', bs'', o', c', by omega,
              RunsTo.trans (RunsTo.one (step_numSecond_term_out .el2 .el1 rfl bs' o c)) hrun⟩
      | true =>
        cases bs with
        | nil => exact ⟨1, _, _, _, _, by omega, RunsTo.one (step_numSecond_nil_out true o c)⟩
        | cons b' bs' =>
          exact ⟨1, _, _, _, _, by omega, RunsTo.one (step_numSecond_bad_out b' bs' o c)⟩

/-- **The linear halting bound**: the machine halts within `4 * |bits| + 1` transitions,
whatever the input — a truncated length, a partial or malformed element, a zero-length field,
or a trailing suffix. -/
theorem listReader_halts (bs : List Bool) (o : List OutSym) :
    ∃ (k : Nat) (s' : St) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      k ≤ 4 * bs.length + 1 ∧
        runSteps listProgram k (cfg .start .len1 bs o []) = some (hlt s' bs' o' c') := by
  obtain ⟨k, s', bs', o', c', hk, hrun⟩ :=
    halts_from (4 * bs.length) bs o [] .start .len1 (by simp) (by simp)
  exact ⟨k, s', bs', o', c', hk, hrun⟩

/-! ## The halting configuration is unique

A machine run is deterministic, so a configuration reaches **at most one** halted
configuration, at **one** step count. That is what turns a success theorem and a rejection
theorem into an observation equivalence: the two runs cannot be about different halts. -/

section Unique

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ}

theorem runSteps_bind_add : ∀ (m k : Nat) (c : TM2.Cfg Γ Λ σ),
    runSteps M (k + m) c = (runSteps M k c).bind (runSteps M m) := by
  intro m
  induction m with
  | zero => intro k c; simp [runSteps_zero]
  | succ m ih =>
    intro k c
    rw [show k + (m + 1) = k + m + 1 from rfl, runSteps_succ_right, ih k c]
    cases h : runSteps M k c with
    | none => simp
    | some d => simp [runSteps_succ_right]

/-- **Determinism of the observation**: the halted configuration a run reaches, and the
number of transitions it takes to reach it, are unique. -/
theorem halt_unique {k k' : Nat} {c h h' : TM2.Cfg Γ Λ σ}
    (hk : runSteps M k c = some h) (hh : Halted M h)
    (hk' : runSteps M k' c = some h') (hh' : Halted M h') : h = h' ∧ k = k' := by
  rcases Nat.le_total k k' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [runSteps_bind_add, hk, Option.bind_some] at hk'
    cases d with
    | zero =>
      rw [runSteps_zero, Option.some.injEq] at hk'
      exact ⟨hk', by omega⟩
    | succ d =>
      rw [runSteps_succ, hh] at hk'
      exact absurd hk' (by simp)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [runSteps_bind_add, hk', Option.bind_some] at hk
    cases d with
    | zero =>
      rw [runSteps_zero, Option.some.injEq] at hk
      exact ⟨hk.symm, by omega⟩
    | succ d =>
      rw [runSteps_succ, hh'] at hk
      exact absurd hk (by simp)

end Unique

/-! ## Rejection on every malformed number

The number stages are **total**: on a bit string the specification rejects, the machine halts
in `reject`. Proved by length-bounded induction, once per instantiation. -/

theorem num_fail_cnt : ∀ (k : Nat) (bs : List Bool), bs.length ≤ k →
    Stage.decNatBits bs = none → ∀ (o : List OutSym) (c : List Unit),
      ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
        RunsTo listProgram j (cfg .start .len1 bs o c) (hlt .reject bs' o' c') := by
  intro k
  induction k with
  | zero =>
    intro bs hlen _ o c
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨1, _, _, _, RunsTo.one (step_numFirst_nil .len1 .len2 rfl .start o c)⟩
  | succ k ih =>
    intro bs hlen h o c
    match bs with
    | [] => exact ⟨1, _, _, _, RunsTo.one (step_numFirst_nil .len1 .len2 rfl .start o c)⟩
    | [b] =>
      exact ⟨1 + 1, _, _, _, RunsTo.trans
        (RunsTo.one (step_numFirst_cons .len1 .len2 rfl .start b [] o c))
        (RunsTo.one (step_numSecond_nil_cnt b o c))⟩
    | true :: b :: bs' =>
      exact ⟨1 + 1, _, _, _, RunsTo.trans
        (RunsTo.one (step_numFirst_cons .len1 .len2 rfl .start true (b :: bs') o c))
        (RunsTo.one (step_numSecond_bad_cnt b bs' o c))⟩
    | false :: true :: bs' => rw [Stage.decNatBits] at h; exact absurd h (by simp)
    | false :: false :: bs' =>
      have h' : Stage.decNatBits bs' = none := by
        rw [Stage.decNatBits] at h
        cases hd : Stage.decNatBits bs' with
        | none => rfl
        | some p => rw [hd] at h; exact absurd h (by simp)
      have hlen' : bs'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      obtain ⟨j, bs'', o', c', hrun⟩ := ih bs' hlen' h' o (() :: c)
      exact ⟨1 + 1 + j, bs'', o', c', RunsTo.trans (RunsTo.trans
        (RunsTo.one (step_numFirst_cons .len1 .len2 rfl .start false (false :: bs') o c))
        (RunsTo.one (step_numSecond_unit_cnt .len2 .len1 rfl bs' o c))) hrun⟩

theorem num_fail_out : ∀ (k : Nat) (bs : List Bool), bs.length ≤ k →
    Stage.decNatBits bs = none → ∀ (o : List OutSym) (c : List Unit),
      ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
        RunsTo listProgram j (cfg .start .el1 bs o c) (hlt .reject bs' o' c') := by
  intro k
  induction k with
  | zero =>
    intro bs hlen _ o c
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨1, _, _, _, RunsTo.one (step_numFirst_nil .el1 .el2 rfl .start o c)⟩
  | succ k ih =>
    intro bs hlen h o c
    match bs with
    | [] => exact ⟨1, _, _, _, RunsTo.one (step_numFirst_nil .el1 .el2 rfl .start o c)⟩
    | [b] =>
      exact ⟨1 + 1, _, _, _, RunsTo.trans
        (RunsTo.one (step_numFirst_cons .el1 .el2 rfl .start b [] o c))
        (RunsTo.one (step_numSecond_nil_out b o c))⟩
    | true :: b :: bs' =>
      exact ⟨1 + 1, _, _, _, RunsTo.trans
        (RunsTo.one (step_numFirst_cons .el1 .el2 rfl .start true (b :: bs') o c))
        (RunsTo.one (step_numSecond_bad_out b bs' o c))⟩
    | false :: true :: bs' => rw [Stage.decNatBits] at h; exact absurd h (by simp)
    | false :: false :: bs' =>
      have h' : Stage.decNatBits bs' = none := by
        rw [Stage.decNatBits] at h
        cases hd : Stage.decNatBits bs' with
        | none => rfl
        | some p => rw [hd] at h; exact absurd h (by simp)
      have hlen' : bs'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      obtain ⟨j, bs'', o', c', hrun⟩ := ih bs' hlen' h' (OutSym.tick :: o) c
      exact ⟨1 + 1 + j, bs'', o', c', RunsTo.trans (RunsTo.trans
        (RunsTo.one (step_numFirst_cons .el1 .el2 rfl .start false (false :: bs') o c))
        (RunsTo.one (step_numSecond_unit_out .el2 .el1 rfl bs' o c))) hrun⟩

/-! ## Rejection in the counted loop

If the elements fail to decode, the loop rejects: the failing element is reached by running
the well-formed ones to the continuation and dispatching once more. -/

theorem loop_fail : ∀ (n : Nat) (bs : List Bool), decCountBits n bs = none →
    ∀ (s : St) (o : List OutSym) (c : List Unit),
      ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
        RunsTo listProgram j (cfg s .loop bs o (List.replicate n () ++ c))
          (hlt .reject bs' o' c') := by
  intro n
  induction n with
  | zero => intro bs h; rw [decCountBits] at h; exact absurd h (by simp)
  | succ n ih =>
    intro bs h s o c
    rw [decCountBits] at h
    have hstep : RunsTo listProgram 1
        (cfg s .loop bs o (List.replicate (n + 1) () ++ c))
        (cfg .start .el1 bs o (List.replicate n () ++ c)) := by
      have hc : List.replicate (n + 1) () ++ c = () :: (List.replicate n () ++ c) := by
        simp only [List.replicate_succ, List.cons_append]
      rw [hc]
      exact RunsTo.one (step_loop_cons' s bs o _)
    cases hd : Stage.decNatBits bs with
    | none =>
      obtain ⟨j, bs', o', c', hrun⟩ :=
        num_fail_out bs.length bs le_rfl hd o (List.replicate n () ++ c)
      exact ⟨1 + j, bs', o', c', RunsTo.trans hstep hrun⟩
    | some p =>
      simp only [hd] at h
      have hbs : bs = numBits p.1 ++ p.2 := decNatBits_sound bs.length bs le_rfl p.1 p.2 hd
      have hel : RunsTo listProgram (2 * p.1 + 2)
          (cfg .start .el1 bs o (List.replicate n () ++ c))
          (cfg .term .loop p.2 (OutSym.sep :: (List.replicate p.1 OutSym.tick ++ o))
            (List.replicate n () ++ c)) := by
        rw [hbs]
        exact el_one p.1 p.2 o _
      have h2 : decCountBits n p.2 = none := by
        cases hc : decCountBits n p.2 with
        | none => rfl
        | some q => simp only [hc] at h; exact absurd h (by simp)
      obtain ⟨j, bs', o', c', hrun⟩ := ih p.2 h2 .term
        (OutSym.sep :: (List.replicate p.1 OutSym.tick ++ o)) c
      exact ⟨1 + (2 * p.1 + 2) + j, bs', o', c',
        RunsTo.trans (RunsTo.trans hstep hel) hrun⟩

/-- **Rejection on decoder failure**: whenever the specification fails, the machine halts in
`reject`. -/
theorem listReader_reject {bs : List Bool} (h : decListBits bs = none) (o : List OutSym) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      RunsTo listProgram j (cfg .start .len1 bs o []) (hlt .reject bs' o' c') := by
  rw [decListBits] at h
  cases hd : Stage.decNatBits bs with
  | none => exact num_fail_cnt bs.length bs le_rfl hd o []
  | some p =>
    simp only [hd] at h
    have hbs : bs = numBits p.1 ++ p.2 := decNatBits_sound bs.length bs le_rfl p.1 p.2 hd
    have hpre : RunsTo listProgram (2 * p.1 + 2) (cfg .start .len1 bs o [])
        (cfg .term .loop p.2 o (List.replicate p.1 () ++ [])) := by
      rw [hbs]
      exact len_prefix p.1 p.2 o []
    obtain ⟨j, bs', o', c', hrun⟩ := loop_fail p.1 p.2 h .term o []
    exact ⟨2 * p.1 + 2 + j, bs', o', c', RunsTo.trans hpre hrun⟩

/-! ## Observation equivalence -/

/-- **The machine decides the field specification, with its whole observation.** From any bit
string the machine halts within the uniform bound; it accepts **iff** the specification
succeeds; and when it succeeds the halted configuration is exactly the framed output, the
unread suffix and an empty work stack, reached in exactly `listCost ms` transitions. -/
theorem listReader_decides (bs : List Bool) :
    ∃ (k : Nat) (h : TM2.Cfg alph Lbl St), k ≤ 4 * bs.length + 1 ∧
      runSteps listProgram k (cfg .start .len1 bs [] []) = some h ∧
      Halted listProgram h ∧
      (accepts h = true ↔ (decListBits bs).isSome = true) ∧
      (∀ (ms : List Nat) (rest : List Bool), decListBits bs = some (ms, rest) →
        h = hlt .accept rest (framed ms) [] ∧ k = listCost ms) := by
  obtain ⟨k, s', bs', o', c', hk, hrun⟩ := listReader_halts bs []
  refine ⟨k, hlt s' bs' o' c', hk, hrun, halted_hlt s' bs' o' c', ?_, ?_⟩
  · constructor
    · intro hacc
      rw [accepts_hlt] at hacc
      obtain rfl : s' = St.accept := by simpa using hacc
      cases hd : decListBits bs with
      | none =>
        obtain ⟨j, bs'', o'', c'', hrej⟩ := listReader_reject hd []
        obtain ⟨heq, -⟩ := halt_unique hrun (halted_hlt _ _ _ _) hrej (halted_hlt _ _ _ _)
        have hst : St.accept = St.reject := congrArg TM2.Cfg.var heq
        exact absurd hst (by simp)
      | some p => rfl
    · intro hsome
      obtain ⟨p, hd⟩ := Option.isSome_iff_exists.1 (by simpa using hsome)
      have hsucc := listReader_success (ms := p.1) (rest := p.2) (by rw [hd])
      obtain ⟨heq, -⟩ := halt_unique hrun (halted_hlt _ _ _ _) hsucc (halted_hlt _ _ _ _)
      rw [accepts_hlt]
      have hst : s' = St.accept := congrArg TM2.Cfg.var heq
      simp [hst]
  · intro ms rest hd
    have hsucc := listReader_success hd
    obtain ⟨heq, hkk⟩ := halt_unique hrun (halted_hlt _ _ _ _) hsucc (halted_hlt _ _ _ _)
    exact ⟨heq, hkk⟩

/-! ## The `Program` initialization path

`listReader`'s input alphabet is `Bool`, so the configuration `Turing.initList` builds — the
one the `Program` wrapper starts a machine in — is the field machine's entry configuration. -/

theorem initList_inp (bs : List Bool) :
    (Turing.initList listReader bs).stk Stk.inp = bs := rfl

theorem initList_out (bs : List Bool) :
    (Turing.initList listReader bs).stk Stk.out = ([] : List OutSym) := by
  simp [Turing.initList, listReader]

theorem initList_cnt (bs : List Bool) :
    (Turing.initList listReader bs).stk Stk.cnt = ([] : List Unit) := by
  simp [Turing.initList, listReader]

theorem initList_eq (bs : List Bool) :
    Turing.initList listReader bs = cfg .start .len1 bs [] [] := by
  have h : Turing.initList listReader bs
      = TM2.Cfg.mk (some Lbl.len1) St.start (Turing.initList listReader bs).stk := rfl
  rw [h]
  show TM2.Cfg.mk (some Lbl.len1) St.start ((Turing.initList listReader bs).stk)
    = TM2.Cfg.mk (some Lbl.len1) St.start (stk3 bs [] [])
  refine congrArg (TM2.Cfg.mk (some Lbl.len1) St.start) ?_
  funext k
  cases k
  · exact initList_inp bs
  · exact initList_out bs
  · exact initList_cnt bs

end Silmaril.Proofs.Computability.Pds.ListStage
