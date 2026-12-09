module

public import Silmaril.Computability.Pds.Schema.Defs
public import Silmaril.Proofs.Computability.Pds.ListStage

public section

namespace Silmaril.Proofs.Computability.Pds.Schema

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.ListStage
open Silmaril.Computability.Pds.Schema
open Turing

/-! ## The builders are the list stage's

The generic builders agree with [the list stage's](../../../Computability/Pds/ListStage/Defs.lean)
by definition, so a compiled field and the standalone machine are the same statements. -/

theorem numFirst_eq (next : Lbl) : numFirst next = numFirstG next := rfl

theorem numSecond_eq (tgt : Stk) (sym : alph tgt) (again : Lbl)
    (onTerm : TM2.Stmt alph Lbl St) :
    numSecond tgt sym again onTerm = numSecondG tgt sym again onTerm := rfl

theorem cfg_eq (s : St) (l : Lbl) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    cfg s l bs o c = cfgG s l bs o c := rfl

theorem hlt_eq (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    hlt s bs o c = hltG s bs o c := rfl

/-! ## The generic transition lemmas

Proved once against a hypothesis `M L = numFirstG next`, for an arbitrary machine over the
three stacks. -/

section Steps

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St}

theorem step_numFirstG_cons (L next : Λ) (hL : M L = numFirstG next) (s : St) (b : Bool)
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG s L (b :: bs) o c) = some (cfgG (.got b) next bs o c) := by
  show some (TM2.stepAux (M L) s (stk3 (b :: bs) o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some next) (St.got b)
      (Function.update (stk3 (b :: bs) o c) Stk.inp bs)) = _
  rw [ListStage.upd_inp]
  rfl

theorem step_numFirstG_nil (L next : Λ) (hL : M L = numFirstG next) (s : St)
    (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG s L [] o c) = some (hltG .reject [] o c) := by
  show some (TM2.stepAux (M L) s (stk3 [] o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stk3 ([] : List Bool) o c) Stk.inp [])) = _
  rw [ListStage.upd_inp]
  rfl

theorem step_numSecondG_unit_out (L again : Λ) (onTerm : TM2.Stmt alph Λ St)
    (hL : M L = numSecondG .out .tick again onTerm)
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG (.got false) L (false :: bs) o c)
      = some (cfgG .start again bs (OutSym.tick :: o) c) := by
  show some (TM2.stepAux (M L) (St.got false) (stk3 (false :: bs) o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some again) St.start
      (Function.update (Function.update (stk3 (false :: bs) o c) Stk.inp bs)
        Stk.out (OutSym.tick :: o))) = _
  rw [ListStage.upd_inp, ListStage.upd_out]
  rfl

/-- **The continuation transition**: at the terminator the separator is written, the state is
reset and control passes to `cont` — one transition. -/
theorem step_numSecondG_term_out (L again cont : Λ)
    (hL : M L = numSecondG .out .tick again (doneWith cont))
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG (.got false) L (true :: bs) o c)
      = some (cfgG .start cont bs (OutSym.sep :: o) c) := by
  show some (TM2.stepAux (M L) (St.got false) (stk3 (true :: bs) o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk (some cont) St.start
      (Function.update (Function.update (stk3 (true :: bs) o c) Stk.inp bs)
        Stk.out (OutSym.sep :: o))) = _
  rw [ListStage.upd_inp, ListStage.upd_out]
  rfl

theorem step_numSecondG_nil (L again : Λ) (tgt : Stk) (sym : alph tgt)
    (onTerm : TM2.Stmt alph Λ St) (hL : M L = numSecondG tgt sym again onTerm) (b : Bool)
    (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG (.got b) L [] o c) = some (hltG .reject [] o c) := by
  show some (TM2.stepAux (M L) (St.got b) (stk3 [] o c)) = _
  rw [hL]
  cases b with
  | false =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stk3 ([] : List Bool) o c) Stk.inp [])) = _
    rw [ListStage.upd_inp]
    rfl
  | true =>
    show some (TM2.Cfg.mk none St.reject
        (Function.update (stk3 ([] : List Bool) o c) Stk.inp [])) = _
    rw [ListStage.upd_inp]
    rfl

theorem step_numSecondG_bad (L again : Λ) (tgt : Stk) (sym : alph tgt)
    (onTerm : TM2.Stmt alph Λ St) (hL : M L = numSecondG tgt sym again onTerm) (b : Bool)
    (bs : List Bool) (o : List OutSym) (c : List Unit) :
    TM2.step M (cfgG (.got true) L (b :: bs) o c) = some (hltG .reject bs o c) := by
  show some (TM2.stepAux (M L) (St.got true) (stk3 (b :: bs) o c)) = _
  rw [hL]
  show some (TM2.Cfg.mk none St.reject
      (Function.update (stk3 (b :: bs) o c) Stk.inp bs)) = _
  rw [ListStage.upd_inp]
  rfl

theorem halted_hltG (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    Halted M (hltG s bs o c) := rfl

theorem acceptsG_hltG (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    acceptsG (hltG (Λ := Λ) s bs o c) = (s == St.accept) := rfl

end Steps

/-! ## The compiled number field, with its continuation

One theorem per behaviour, for an arbitrary machine containing the two labels. -/

section NumStage

variable {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} {L1 L2 cont : Λ}

/-- **The units**: exactly two transitions each, one output tick each. -/
theorem numStage_ticks (h1 : M L1 = numFirstG L2)
    (h2 : M L2 = numSecondG .out .tick L1 (doneWith cont)) :
    ∀ (m : Nat) (bs : List Bool) (o : List OutSym) (c : List Unit),
      RunsTo M (2 * m) (cfgG .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) o c)
        (cfgG .start L1 bs (List.replicate m OutSym.tick ++ o) c) := by
  intro m
  induction m with
  | zero =>
    intro bs o c
    simpa [tokensBits] using RunsTo.refl M (cfgG .start L1 bs o c)
  | succ m ih =>
    intro bs o c
    have hbits : tokensBits (List.replicate (m + 1) Tok.u) ++ bs
        = false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs) := by
      simp only [List.replicate_succ, tokensBits, List.flatMap_cons, tokenBits,
        List.cons_append, List.nil_append]
    have houts : List.replicate (m + 1) OutSym.tick ++ o
        = List.replicate m OutSym.tick ++ (OutSym.tick :: o) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [hbits, houts]
    have hstep : RunsTo M (1 + 1)
        (cfgG .start L1 (false :: false :: (tokensBits (List.replicate m Tok.u) ++ bs)) o c)
        (cfgG .start L1 (tokensBits (List.replicate m Tok.u) ++ bs) (OutSym.tick :: o) c) :=
      RunsTo.trans (RunsTo.one (step_numFirstG_cons L1 L2 h1 .start false _ o c))
        (RunsTo.one (step_numSecondG_unit_out L2 L1 (doneWith cont) h2 _ o c))
    have h := RunsTo.trans hstep (ih bs (OutSym.tick :: o) c)
    have hc : 1 + 1 + 2 * m = 2 * (m + 1) := by omega
    rw [hc] at h
    exact h

/-- **The whole field, run to its continuation**: exactly `2 * m + 2` transitions, the number
in ticks under a separator, the machine at `cont` in state `start` — exactly what the next
field's theorems assume. -/
theorem numStage_run (h1 : M L1 = numFirstG L2)
    (h2 : M L2 = numSecondG .out .tick L1 (doneWith cont)) (m : Nat) (bs : List Bool)
    (o : List OutSym) (c : List Unit) :
    RunsTo M (2 * m + 2) (cfgG .start L1 (numBits m ++ bs) o c)
      (cfgG .start cont bs (OutSym.sep :: (List.replicate m OutSym.tick ++ o)) c) := by
  rw [Silmaril.Computability.Pds.ListStage.numBits_eq, List.append_assoc]
  refine RunsTo.trans (numStage_ticks h1 h2 m ([false, true] ++ bs) o c) ?_
  exact RunsTo.trans
    (RunsTo.one (step_numFirstG_cons L1 L2 h1 .start false _ _ c))
    (RunsTo.one (step_numSecondG_term_out L2 L1 cont h2 bs _ c))

/-- **Rejection**: when the specification fails the field halts in `reject`, within
`|bits| + 2` transitions. -/
theorem numStage_fail (h1 : M L1 = numFirstG L2)
    (h2 : M L2 = numSecondG .out .tick L1 (doneWith cont)) :
    ∀ (k : Nat) (bs : List Bool), bs.length ≤ k → Stage.decNatBits bs = none →
      ∀ (o : List OutSym) (c : List Unit),
        ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
          j ≤ bs.length + 2 ∧
            RunsTo M j (cfgG .start L1 bs o c) (hltG .reject bs' o' c') := by
  intro k
  induction k with
  | zero =>
    intro bs hlen _ o c
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨1, _, _, _, by simp, RunsTo.one (step_numFirstG_nil L1 L2 h1 .start o c)⟩
  | succ k ih =>
    intro bs hlen h o c
    match bs with
    | [] =>
      exact ⟨1, _, _, _, by simp, RunsTo.one (step_numFirstG_nil L1 L2 h1 .start o c)⟩
    | [b] =>
      refine ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_numFirstG_cons L1 L2 h1 .start b [] o c))
        (RunsTo.one (step_numSecondG_nil L2 L1 .out .tick (doneWith cont) h2 b o c))⟩
    | true :: b :: bs' =>
      refine ⟨1 + 1, _, _, _, by simp, RunsTo.trans
        (RunsTo.one (step_numFirstG_cons L1 L2 h1 .start true (b :: bs') o c))
        (RunsTo.one (step_numSecondG_bad L2 L1 .out .tick (doneWith cont) h2 b bs' o c))⟩
    | false :: true :: bs' => rw [Stage.decNatBits] at h; exact absurd h (by simp)
    | false :: false :: bs' =>
      have h' : Stage.decNatBits bs' = none := by
        rw [Stage.decNatBits] at h
        cases hd : Stage.decNatBits bs' with
        | none => rfl
        | some p => rw [hd] at h; exact absurd h (by simp)
      have hlen' : bs'.length ≤ k := by simp only [List.length_cons] at hlen; omega
      obtain ⟨j, bs'', o', c', hj, hrun⟩ := ih bs' hlen' h' (OutSym.tick :: o) c
      refine ⟨1 + 1 + j, bs'', o', c', ?_, RunsTo.trans (RunsTo.trans
        (RunsTo.one (step_numFirstG_cons L1 L2 h1 .start false (false :: bs') o c))
        (RunsTo.one (step_numSecondG_unit_out L2 L1 (doneWith cont) h2 bs' o c))) hrun⟩
      simp only [List.length_cons]
      omega

end NumStage

/-! ## The list field, embedded

`targetProgram` contains the list-field program verbatim at the `Sum.inr` labels, so every
field theorem transfers step for step. -/

theorem extends_field : Extends listProgram targetProgram Sum.inr := fun _ => rfl

theorem map_cfg (s : St) (l : Lbl) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    Cfg.mapLabel (Sum.inr : Lbl → TLbl) (cfg s l bs o c)
      = cfgG s (Sum.inr l : TLbl) bs o c := rfl

theorem map_hlt (s : St) (bs : List Bool) (o : List OutSym) (c : List Unit) :
    Cfg.mapLabel (Sum.inr : Lbl → TLbl) (hlt s bs o c) = hltG (Λ := TLbl) s bs o c := rfl

/-- The embedded field's whole run, inside the target machine. -/
theorem field_run (ms : List Nat) (bs : List Bool) (o : List OutSym) :
    RunsTo targetProgram (listCost ms)
      (cfgG .start (Sum.inr Lbl.len1) (numBits ms.length ++ (elemsBits ms ++ bs)) o [])
      (hltG .accept bs (framed ms ++ o) []) := by
  have h := RunsTo_relabel (f := Sum.inr) extends_field (listReader_run ms bs o)
  rw [map_cfg, map_hlt] at h
  exact h

/-- The embedded field's rejection, inside the target machine. -/
theorem field_reject {bs : List Bool} (h : decListBits bs = none) (o : List OutSym) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      RunsTo targetProgram j (cfgG .start (Sum.inr Lbl.len1) bs o [])
        (hltG .reject bs' o' c') := by
  obtain ⟨j, bs', o', c', hrun⟩ := listReader_reject h o
  refine ⟨j, bs', o', c', ?_⟩
  have h2 := RunsTo_relabel (f := Sum.inr) extends_field hrun
  rw [map_cfg, map_hlt] at h2
  exact h2

/-- The embedded field's halting bound, inside the target machine. -/
theorem field_halts (bs : List Bool) (o : List OutSym) :
    ∃ (k : Nat) (s' : St) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      k ≤ 4 * bs.length + 1 ∧
        runSteps targetProgram k (cfgG .start (Sum.inr Lbl.len1) bs o [])
          = some (hltG s' bs' o' c') := by
  obtain ⟨k, s', bs', o', c', hk, hrun⟩ := listReader_halts bs o
  refine ⟨k, s', bs', o', c', hk, ?_⟩
  have h2 := RunsTo_relabel (f := Sum.inr) extends_field hrun
  rw [map_cfg, map_hlt] at h2
  exact h2

/-! ## The production's own labels -/

theorem loc1_eq : targetProgram (Sum.inl NLbl.n1) = numFirstG (Sum.inl NLbl.n2) := rfl

theorem loc2_eq : targetProgram (Sum.inl NLbl.n2)
    = numSecondG .out .tick (Sum.inl NLbl.n1) (doneWith (Sum.inr Lbl.len1)) := rfl

/-! ## Correctness of the production -/

theorem length_numBits (m : Nat) : (numBits m).length = 2 * m + 2 := by
  rw [numBits, Machine.length_tokensBits, Encode.length_encNat]
  omega

/-- **The machine reads a target**: the location stage runs to the field's entry label, the
field runs to its halt, and the counts add to `targetCost`. The output stack is the same
serialization the field uses, extended by the location. -/
theorem targetReader_success {bs : List Bool} {loc : Nat} {push : List Nat}
    {rest : List Bool} (h : decTargetBits bs = some ((loc, push), rest)) :
    runSteps targetProgram (targetCost loc push)
        (cfgG .start (Sum.inl NLbl.n1) bs [] [])
      = some (hltG .accept rest (framed (loc :: push)) []) := by
  rw [decTargetBits] at h
  cases hd : Stage.decNatBits bs with
  | none => simp [hd] at h
  | some p =>
    simp only [hd] at h
    cases hl : decListBits p.2 with
    | none => simp [hl] at h
    | some q =>
      simp only [hl] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hloc, hpush⟩, hrest⟩ := h
      subst hloc
      subst hpush
      subst hrest
      have hbs : bs = numBits p.1 ++ p.2 :=
        ListStage.decNatBits_sound bs.length bs le_rfl p.1 p.2 hd
      have hp2 : p.2 = numBits q.1.length ++ (elemsBits q.1 ++ q.2) := decListBits_sound hl
      have h1 : RunsTo targetProgram (2 * p.1 + 2)
          (cfgG .start (Sum.inl NLbl.n1) bs [] [])
          (cfgG .start (Sum.inr Lbl.len1) p.2
            (OutSym.sep :: (List.replicate p.1 OutSym.tick ++ [])) []) := by
        rw [hbs]
        exact numStage_run loc1_eq loc2_eq p.1 p.2 [] []
      have h2 : RunsTo targetProgram (listCost q.1)
          (cfgG .start (Sum.inr Lbl.len1) p.2
            (OutSym.sep :: (List.replicate p.1 OutSym.tick ++ [])) [])
          (hltG .accept q.2
            (framed q.1 ++ (OutSym.sep :: (List.replicate p.1 OutSym.tick ++ []))) []) := by
        rw [hp2]
        exact field_run q.1 q.2 _
      have h3 := RunsTo.trans h1 h2
      rw [show targetCost p.1 q.1 = 2 * p.1 + 2 + listCost q.1 from rfl]
      have hframe : framed (p.1 :: q.1)
          = framed q.1 ++ (OutSym.sep :: (List.replicate p.1 OutSym.tick ++ [])) := by
        rw [framed]
        simp
      rw [hframe]
      exact h3

/-- **Rejection on decoder failure**, at the location or anywhere inside the field. -/
theorem targetReader_reject {bs : List Bool} (h : decTargetBits bs = none) :
    ∃ (j : Nat) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      RunsTo targetProgram j (cfgG .start (Sum.inl NLbl.n1) bs [] [])
        (hltG .reject bs' o' c') := by
  rw [decTargetBits] at h
  cases hd : Stage.decNatBits bs with
  | none =>
    obtain ⟨j, bs', o', c', -, hrun⟩ :=
      numStage_fail loc1_eq loc2_eq bs.length bs le_rfl hd [] []
    exact ⟨j, bs', o', c', hrun⟩
  | some p =>
    simp only [hd] at h
    have hl : decListBits p.2 = none := by
      cases hl : decListBits p.2 with
      | none => rfl
      | some q => simp only [hl] at h; exact absurd h (by simp)
    have hbs : bs = numBits p.1 ++ p.2 := ListStage.decNatBits_sound bs.length bs le_rfl p.1 p.2 hd
    have h1 : RunsTo targetProgram (2 * p.1 + 2)
        (cfgG .start (Sum.inl NLbl.n1) bs [] [])
        (cfgG .start (Sum.inr Lbl.len1) p.2
          (OutSym.sep :: (List.replicate p.1 OutSym.tick ++ [])) []) := by
      rw [hbs]
      exact numStage_run loc1_eq loc2_eq p.1 p.2 [] []
    obtain ⟨j, bs', o', c', hrun⟩ := field_reject hl _
    exact ⟨2 * p.1 + 2 + j, bs', o', c', RunsTo.trans h1 hrun⟩

/-- **The linear halting bound on every input**: at most `4 * |bits| + 3` transitions,
whatever the bits are. -/
theorem targetReader_halts (bs : List Bool) :
    ∃ (k : Nat) (s' : St) (bs' : List Bool) (o' : List OutSym) (c' : List Unit),
      k ≤ 4 * bs.length + 3 ∧
        runSteps targetProgram k (cfgG .start (Sum.inl NLbl.n1) bs [] [])
          = some (hltG s' bs' o' c') := by
  cases hd : Stage.decNatBits bs with
  | none =>
    obtain ⟨j, bs', o', c', hj, hrun⟩ :=
      numStage_fail loc1_eq loc2_eq bs.length bs le_rfl hd [] []
    exact ⟨j, .reject, bs', o', c', by omega, hrun⟩
  | some p =>
    have hbs : bs = numBits p.1 ++ p.2 := ListStage.decNatBits_sound bs.length bs le_rfl p.1 p.2 hd
    have hlen : bs.length = 2 * p.1 + 2 + p.2.length := by
      rw [hbs, List.length_append, length_numBits]
    have h1 : RunsTo targetProgram (2 * p.1 + 2)
        (cfgG .start (Sum.inl NLbl.n1) bs [] [])
        (cfgG .start (Sum.inr Lbl.len1) p.2
          (OutSym.sep :: (List.replicate p.1 OutSym.tick ++ [])) []) := by
      rw [hbs]
      exact numStage_run loc1_eq loc2_eq p.1 p.2 [] []
    obtain ⟨k, s', bs', o', c', hk, hrun⟩ := field_halts p.2 _
    refine ⟨2 * p.1 + 2 + k, s', bs', o', c', by omega, ?_⟩
    exact RunsTo.trans h1 hrun

/-- **Observation equivalence for the production.** The machine halts within the bound; it
accepts **iff** `decTargetBits` succeeds; and on success the halted configuration is exactly
the serialized target, the unread suffix and an empty work stack, at exactly `targetCost`
transitions. -/
theorem targetReader_decides (bs : List Bool) :
    ∃ (k : Nat) (h : TM2.Cfg alph TLbl St), k ≤ 4 * bs.length + 3 ∧
      runSteps targetProgram k (cfgG .start (Sum.inl NLbl.n1) bs [] []) = some h ∧
      Halted targetProgram h ∧
      (acceptsG h = true ↔ (decTargetBits bs).isSome = true) ∧
      (∀ (loc : Nat) (push : List Nat) (rest : List Bool),
        decTargetBits bs = some ((loc, push), rest) →
          h = hltG .accept rest (framed (loc :: push)) [] ∧ k = targetCost loc push) := by
  obtain ⟨k, s', bs', o', c', hk, hrun⟩ := targetReader_halts bs
  refine ⟨k, hltG s' bs' o' c', hk, hrun, halted_hltG s' bs' o' c', ?_, ?_⟩
  · constructor
    · intro hacc
      rw [acceptsG_hltG] at hacc
      obtain rfl : s' = St.accept := by simpa using hacc
      cases hd : decTargetBits bs with
      | none =>
        obtain ⟨j, bs'', o'', c'', hrej⟩ := targetReader_reject hd
        obtain ⟨heq, -⟩ := halt_unique hrun (halted_hltG _ _ _ _) hrej (halted_hltG _ _ _ _)
        have hst : St.accept = St.reject := congrArg TM2.Cfg.var heq
        exact absurd hst (by simp)
      | some p => rfl
    · intro hsome
      obtain ⟨p, hd⟩ := Option.isSome_iff_exists.1 (by simpa using hsome)
      have hsucc := targetReader_success (loc := p.1.1) (push := p.1.2) (rest := p.2)
        (by rw [hd])
      obtain ⟨heq, -⟩ := halt_unique hrun (halted_hltG _ _ _ _) hsucc (halted_hltG _ _ _ _)
      rw [acceptsG_hltG]
      have hst : s' = St.accept := congrArg TM2.Cfg.var heq
      simp [hst]
  · intro loc push rest hd
    have hsucc := targetReader_success hd
    obtain ⟨heq, hkk⟩ := halt_unique hrun (halted_hltG _ _ _ _) hsucc (halted_hltG _ _ _ _)
    exact ⟨heq, hkk⟩

/-! ## The `Program` initialization path -/

theorem initList_inp (bs : List Bool) :
    (Turing.initList targetReader bs).stk Stk.inp = bs := rfl

theorem initList_out (bs : List Bool) :
    (Turing.initList targetReader bs).stk Stk.out = ([] : List OutSym) := by
  simp [Turing.initList, targetReader]

theorem initList_cnt (bs : List Bool) :
    (Turing.initList targetReader bs).stk Stk.cnt = ([] : List Unit) := by
  simp [Turing.initList, targetReader]

theorem initList_eq (bs : List Bool) :
    Turing.initList targetReader bs = cfgG .start (Sum.inl NLbl.n1) bs [] [] := by
  have h : Turing.initList targetReader bs
      = TM2.Cfg.mk (some (Sum.inl NLbl.n1 : TLbl)) St.start
        (Turing.initList targetReader bs).stk := rfl
  rw [h]
  show TM2.Cfg.mk (some (Sum.inl NLbl.n1 : TLbl)) St.start
      ((Turing.initList targetReader bs).stk)
    = TM2.Cfg.mk (some (Sum.inl NLbl.n1 : TLbl)) St.start (stk3 bs [] [])
  refine congrArg (TM2.Cfg.mk (some (Sum.inl NLbl.n1 : TLbl)) St.start) ?_
  funext k
  cases k
  · exact initList_inp bs
  · exact initList_out bs
  · exact initList_cnt bs

/-! ## The specification is the grammar's own production -/

/-- **`decTargetBits` is `Encode.decTarget`**, through the two-bits-per-token coding: the same
location and replacement word, the remainder re-encoded. -/
theorem decTargetBits_tokensBits (ts : List Tok) :
    decTargetBits (tokensBits ts)
      = (Encode.decTarget ts).map fun p =>
          ((p.1.location, p.1.push), tokensBits p.2) := by
  rw [decTargetBits, Encode.decTarget, Stage.decNatBits_tokensBits]
  cases hd : Encode.decNat ts with
  | none => simp
  | some p =>
    simp only [Option.map_some, decListBits_tokensBits]
    cases hl : Encode.decListWith Encode.decNat p.2 with
    | none => simp
    | some q => simp

end Silmaril.Proofs.Computability.Pds.Schema
