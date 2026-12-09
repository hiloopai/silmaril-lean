module

public import Silmaril.Computability.Pds.Stage.Defs
public import Silmaril.Proofs.Computability.Pds.Machine

public section

namespace Silmaril.Proofs.Computability.Pds.Stage

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Turing

/-! ## Exact-step runs compose

The sequencing lemma, for an arbitrary machine over arbitrary finite stacks. -/

section Generic

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
variable {M : Λ → TM2.Stmt Γ Λ σ}

theorem runSteps_zero (c : TM2.Cfg Γ Λ σ) : runSteps M 0 c = some c := rfl

theorem runSteps_succ (k : Nat) (c : TM2.Cfg Γ Λ σ) :
    runSteps M (k + 1) c = (TM2.step M c).bind (runSteps M k) := rfl

/-- **Runs compose and their step counts add.** -/
theorem runSteps_add : ∀ (k m : Nat) (c c' c'' : TM2.Cfg Γ Λ σ),
    runSteps M k c = some c' → runSteps M m c' = some c'' →
      runSteps M (k + m) c = some c'' := by
  intro k
  induction k with
  | zero =>
    intro m c c' c'' h₁ h₂
    rw [runSteps_zero, Option.some.injEq] at h₁
    subst h₁
    simpa using h₂
  | succ k ih =>
    intro m c c' c'' h₁ h₂
    rw [runSteps_succ] at h₁
    cases hs : TM2.step M c with
    | none => rw [hs] at h₁; simp at h₁
    | some d =>
      rw [hs] at h₁
      simp only [Option.bind_some] at h₁
      have hsum : k + 1 + m = (k + m) + 1 := by omega
      rw [hsum, runSteps_succ, hs]
      simpa using ih m d c' c'' h₁ h₂

theorem RunsTo.refl (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : RunsTo M 0 c c := rfl

theorem RunsTo.one {c c' : TM2.Cfg Γ Λ σ} (h : TM2.step M c = some c') : RunsTo M 1 c c' := by
  rw [RunsTo, runSteps_succ, h]
  rfl

/-- **Sequencing.** -/
theorem RunsTo.trans {k m : Nat} {c c' c'' : TM2.Cfg Γ Λ σ} (h₁ : RunsTo M k c c')
    (h₂ : RunsTo M m c' c'') : RunsTo M (k + m) c c'' :=
  runSteps_add k m c c' c'' h₁ h₂

theorem runSteps_succ_right : ∀ (k : Nat) (c : TM2.Cfg Γ Λ σ),
    runSteps M (k + 1) c = (runSteps M k c).bind (TM2.step M) := by
  intro k
  induction k with
  | zero =>
    intro c
    cases hs : TM2.step M c with
    | none => simp [runSteps, hs]
    | some d => simp [runSteps, hs]
  | succ k ih =>
    intro c
    rw [runSteps_succ, runSteps_succ (k := k)]
    cases hs : TM2.step M c with
    | none => simp 
    | some d => simp only [Option.bind_some]; exact ih d

/-- **A halted run is exact**: one more transition is not available. -/
theorem runSteps_halt {k : Nat} {c c' : TM2.Cfg Γ Λ σ} (h : runSteps M k c = some c')
    (hh : Halted M c') : runSteps M (k + 1) c = none := by
  rw [runSteps_succ_right, h]
  simpa [Halted] using hh

end Generic

/-! ## The bit reader's transitions -/

theorem bitUpdate_inp (s : BitState) (l : BitLabel) (bs bs' : List Bool) (acc : List Unit) :
    Function.update (bitCfg s l bs acc).stk Stack.inp bs' = (bitCfg s l bs' acc).stk := by
  funext k
  cases k
  · show (if h : Stack.inp = Stack.inp then _ else _) = _
    simp [bitCfg]
  · show (if h : Stack.out = Stack.inp then _ else _) = _
    simp [bitCfg]

theorem bitUpdate_out (s : BitState) (l : BitLabel) (bs : List Bool) (acc acc' : List Unit) :
    Function.update (bitCfg s l bs acc).stk Stack.out acc' = (bitCfg s l bs acc').stk := by
  funext k
  cases k
  · show (if h : Stack.inp = Stack.out then _ else _) = _
    simp [bitCfg]
  · show (if h : Stack.out = Stack.out then _ else _) = _
    simp [bitCfg]

theorem step_first_cons (s : BitState) (b : Bool) (bs : List Bool) (acc : List Unit) :
    TM2.step bitProgram (bitCfg s .first (b :: bs) acc)
      = some (bitCfg (.got b) .second bs acc) := by
  show some (TM2.Cfg.mk (some BitLabel.second) (BitState.got b)
      (Function.update (bitCfg s .first (b :: bs) acc).stk Stack.inp bs)) = _
  rw [bitUpdate_inp]
  rfl

theorem step_first_nil (s : BitState) (acc : List Unit) :
    TM2.step bitProgram (bitCfg s .first [] acc) = some (bitHalt .reject [] acc) := by
  show some (TM2.Cfg.mk none BitState.reject
      (Function.update (bitCfg s .first ([] : List Bool) acc).stk Stack.inp [])) = _
  rw [bitUpdate_inp]
  rfl

theorem step_second_unit (bs : List Bool) (acc : List Unit) :
    TM2.step bitProgram (bitCfg (.got false) .second (false :: bs) acc)
      = some (bitCfg .start .first bs (() :: acc)) := by
  show some (TM2.Cfg.mk (some BitLabel.first) BitState.start
      (Function.update
        (Function.update (bitCfg (.got false) .second (false :: bs) acc).stk Stack.inp bs)
        Stack.out (() :: acc))) = _
  rw [bitUpdate_inp, bitUpdate_out]
  rfl

theorem step_second_term (bs : List Bool) (acc : List Unit) :
    TM2.step bitProgram (bitCfg (.got false) .second (true :: bs) acc)
      = some (bitHalt .accept bs acc) := by
  show some (TM2.Cfg.mk none BitState.accept
      (Function.update (bitCfg (.got false) .second (true :: bs) acc).stk Stack.inp bs)) = _
  rw [bitUpdate_inp]
  rfl

theorem step_second_bad (b : Bool) (bs : List Bool) (acc : List Unit) :
    TM2.step bitProgram (bitCfg (.got true) .second (b :: bs) acc)
      = some (bitHalt .reject bs acc) := by
  show some (TM2.Cfg.mk none BitState.reject
      (Function.update (bitCfg (.got true) .second (b :: bs) acc).stk Stack.inp bs)) = _
  rw [bitUpdate_inp]
  rfl

theorem step_second_nil (b : Bool) (acc : List Unit) :
    TM2.step bitProgram (bitCfg (.got b) .second [] acc)
      = some (bitHalt .reject [] acc) := by
  cases b with
  | false =>
    show some (TM2.Cfg.mk none BitState.reject
        (Function.update (bitCfg (.got false) .second ([] : List Bool) acc).stk
          Stack.inp [])) = _
    rw [bitUpdate_inp]
    rfl
  | true =>
    show some (TM2.Cfg.mk none BitState.reject
        (Function.update (bitCfg (.got true) .second ([] : List Bool) acc).stk
          Stack.inp [])) = _
    rw [bitUpdate_inp]
    rfl

theorem halted_bitHalt (s : BitState) (bs : List Bool) (acc : List Unit) :
    Halted bitProgram (bitHalt s bs acc) := by
  simp [Halted, bitHalt, TM2.step]

theorem bitAccepted_bitHalt (s : BitState) (bs : List Bool) (acc : List Unit) :
    bitAccepted (bitHalt s bs acc) = (s == BitState.accept) := rfl

/-! ## One loop iteration, and the loop

The iteration lemma ends at the `first` label — **not** halted — so it composes; the loop is
then exactly the sequencing lemma applied `n` times. -/

/-- **One `u` pair: two transitions, a tick pushed, back at the loop label.** -/
theorem bitReader_unit (bs : List Bool) (acc : List Unit) :
    RunsTo bitProgram 2 (bitCfg .start .first (false :: false :: bs) acc)
      (bitCfg .start .first bs (() :: acc)) :=
  RunsTo.trans (RunsTo.one (step_first_cons .start false (false :: bs) acc))
    (RunsTo.one (step_second_unit bs acc))

/-- **The loop, run to its continuation**: `n` ticks cost exactly `2 * n` transitions and
leave the machine at the loop label with the rest of the input and `n` ticks. Proved by
iterating `bitReader_unit` through the sequencing lemma. -/
theorem bitReader_ticks : ∀ (n : Nat) (bs : List Bool) (acc : List Unit),
    RunsTo bitProgram (2 * n)
      (bitCfg .start .first (tokensBits (List.replicate n Tok.u) ++ bs) acc)
      (bitCfg .start .first bs (List.replicate n () ++ acc)) := by
  intro n
  induction n with
  | zero =>
    intro bs acc
    simpa [tokensBits] using RunsTo.refl bitProgram (bitCfg .start .first bs acc)
  | succ n ih =>
    intro bs acc
    have hbits : tokensBits (List.replicate (n + 1) Tok.u) ++ bs
        = false :: false :: (tokensBits (List.replicate n Tok.u) ++ bs) := by
      simp [tokensBits, List.replicate_succ, tokenBits]
    have hunits : List.replicate n () ++ (() :: acc) = List.replicate (n + 1) () ++ acc :=
      Machine.unit_list_eq _ _ (by
        simp only [List.length_append, List.length_replicate, List.length_cons]
        omega)
    have hstep := RunsTo.trans
      (bitReader_unit (tokensBits (List.replicate n Tok.u) ++ bs) acc) (ih bs (() :: acc))
    rw [hbits, show 2 * (n + 1) = 2 + 2 * n from by omega, ← hunits]
    exact hstep

/-! ## Correctness against the bit-level specification -/

/-- **The reader's output on a terminated number**: exactly `2 * n + 2` transitions, the
number in unary on the output stack, and the **encoded** remainder on the input stack. -/
theorem bitReader_success : ∀ (k : Nat) (bs : List Bool), bs.length ≤ k →
    ∀ (n : Nat) (rest : List Bool) (acc : List Unit), decNatBits bs = some (n, rest) →
      runSteps bitProgram (2 * n + 2) (bitCfg .start .first bs acc)
        = some (bitHalt .accept rest (List.replicate n () ++ acc)) := by
  intro k
  induction k with
  | zero =>
    intro bs hlen n rest acc h
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    simp [decNatBits] at h
  | succ k ih =>
    intro bs hlen n rest acc h
    match bs with
    | [] => simp [decNatBits] at h
    | [b] => simp [decNatBits] at h
    | false :: false :: bs' =>
      rw [decNatBits] at h
      cases hd : decNatBits bs' with
      | none => rw [hd] at h; simp at h
      | some p =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hn, hrest⟩ := h
        subst hrest
        subst hn
        have hlen' : bs'.length ≤ k := by
          simp only [List.length_cons] at hlen
          omega
        have hrun := ih bs' hlen' p.1 p.2 (() :: acc) hd
        have hstep := (bitReader_unit bs' acc)
        have hcount : 2 + (2 * p.1 + 2) = 2 * (p.1 + 1) + 2 := by omega
        have := RunsTo.trans (M := bitProgram) hstep hrun
        rw [RunsTo] at this
        rw [show 2 * (p.1 + 1) + 2 = 2 + (2 * p.1 + 2) from by omega]
        rw [this]
        congr 1
        exact congrArg _ (Machine.unit_list_eq _ _ (by
          simp only [List.length_append, List.length_replicate, List.length_cons]
          omega))
    | false :: true :: bs' =>
      rw [decNatBits] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hn, hrest⟩ := h
      subst hn
      subst hrest
      have h1 := RunsTo.trans (RunsTo.one (step_first_cons .start false (true :: bs') acc))
        (RunsTo.one (step_second_term bs' acc))
      rw [RunsTo] at h1
      simpa using h1
    | true :: b :: bs' => simp [decNatBits] at h

/-- **The reader halts within `|bits| + 2` transitions and accepts exactly when the
specification succeeds** — truncated and malformed inputs included. -/
theorem bitReader_halts : ∀ (k : Nat) (bs : List Bool), bs.length ≤ k →
    ∀ acc : List Unit, ∃ c, runSteps bitProgram (bitRunLength bs)
      (bitCfg .start .first bs acc) = some c ∧ Halted bitProgram c ∧
      (bitAccepted c = true ↔ (decNatBits bs).isSome = true) := by
  intro k
  induction k with
  | zero =>
    intro bs hlen acc
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    refine ⟨bitHalt .reject [] acc, ?_, halted_bitHalt _ _ _, ?_⟩
    · rw [show bitRunLength ([] : List Bool) = 1 from rfl]
      exact RunsTo.one (step_first_nil .start acc)
    · simp [bitAccepted_bitHalt, decNatBits]
  | succ k ih =>
    intro bs hlen acc
    match bs with
    | [] =>
      refine ⟨bitHalt .reject [] acc, ?_, halted_bitHalt _ _ _, ?_⟩
      · rw [show bitRunLength ([] : List Bool) = 1 from rfl]
        exact RunsTo.one (step_first_nil .start acc)
      · simp [bitAccepted_bitHalt, decNatBits]
    | [b] =>
      refine ⟨bitHalt .reject [] acc, ?_, halted_bitHalt _ _ _, ?_⟩
      · rw [show bitRunLength [b] = 2 from by simp [bitRunLength]]
        exact RunsTo.trans (RunsTo.one (step_first_cons .start b [] acc))
          (RunsTo.one (step_second_nil b acc))
      · simp [bitAccepted_bitHalt, decNatBits]
    | false :: false :: bs' =>
      have hlen' : bs'.length ≤ k := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨c, hrun, hhalt, hacc⟩ := ih bs' hlen' (() :: acc)
      refine ⟨c, ?_, hhalt, ?_⟩
      · rw [show bitRunLength (false :: false :: bs') = 2 + bitRunLength bs' from by
          simp [bitRunLength]; omega]
        exact RunsTo.trans (bitReader_unit bs' acc) hrun
      · rw [hacc, decNatBits]
        cases hd : decNatBits bs' with
        | none => simp 
        | some p => simp 
    | false :: true :: bs' =>
      refine ⟨bitHalt .accept bs' acc, ?_, halted_bitHalt _ _ _, ?_⟩
      · rw [show bitRunLength (false :: true :: bs') = 2 from rfl]
        exact RunsTo.trans (RunsTo.one (step_first_cons .start false (true :: bs') acc))
          (RunsTo.one (step_second_term bs' acc))
      · simp [bitAccepted_bitHalt, decNatBits]
    | true :: b :: bs' =>
      refine ⟨bitHalt .reject bs' acc, ?_, halted_bitHalt _ _ _, ?_⟩
      · rw [show bitRunLength (true :: b :: bs') = 2 from rfl]
        exact RunsTo.trans (RunsTo.one (step_first_cons .start true (b :: bs') acc))
          (RunsTo.one (step_second_bad b bs' acc))
      · simp [bitAccepted_bitHalt, decNatBits]

theorem bitRunLength_le : ∀ (k : Nat) (bs : List Bool), bs.length ≤ k →
    bitRunLength bs ≤ bs.length + 2 := by
  intro k
  induction k with
  | zero =>
    intro bs hlen
    obtain rfl : bs = [] := List.length_eq_zero_iff.1 (by omega)
    simp [bitRunLength]
  | succ k ih =>
    intro bs hlen
    match bs with
    | [] => simp [bitRunLength]
    | [b] => simp [bitRunLength]
    | false :: false :: bs' =>
      have hlen' : bs'.length ≤ k := by
        simp only [List.length_cons] at hlen
        omega
      have := ih bs' hlen'
      rw [show bitRunLength (false :: false :: bs') = bitRunLength bs' + 2 from rfl]
      simp only [List.length_cons]
      omega
    | false :: true :: bs' =>
      rw [show bitRunLength (false :: true :: bs') = 2 from rfl]
      simp only [List.length_cons]
      omega
    | true :: b :: bs' =>
      rw [show bitRunLength (true :: b :: bs') = 2 from rfl]
      simp only [List.length_cons]
      omega

/-! ## The specification agrees with the encoded decoder -/

/-- **The bit-level specification is the encoded decoder, through the coding**: the same
number, and the remainder re-encoded. -/
theorem decNatBits_tokensBits : ∀ ts : List Tok,
    decNatBits (tokensBits ts) = (decNat ts).map fun p => (p.1, tokensBits p.2) := by
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | u =>
      have hb : tokensBits (Tok.u :: ts) = false :: false :: tokensBits ts := by
        simp [tokensBits, tokenBits]
      rw [hb, decNatBits, ih, decNat]
      cases hd : decNat ts with
      | none => simp 
      | some p => simp 
    | s =>
      have hb : tokensBits (Tok.s :: ts) = false :: true :: tokensBits ts := by
        simp [tokensBits, tokenBits]
      rw [hb, decNatBits]
      simp [decNat]
    | l =>
      have hb : tokensBits (Tok.l :: ts) = true :: false :: tokensBits ts := by
        simp [tokensBits, tokenBits]
      rw [hb, decNatBits]
      simp [decNat]
    | r =>
      have hb : tokensBits (Tok.r :: ts) = true :: true :: tokensBits ts := by
        simp [tokensBits, tokenBits]
      rw [hb, decNatBits]
      simp [decNat]

/-! ## The `Program` initialization path

The stage's input alphabet is `Bool`, so `Turing.initList` — what the `Program` wrapper
starts a machine with — is literally the stage's entry configuration. -/

theorem initList_var (bs : List Bool) :
    (Turing.initList bitReader bs).var = BitState.start := rfl

theorem initList_label (bs : List Bool) :
    (Turing.initList bitReader bs).l = some BitLabel.first := rfl

theorem initList_inp (bs : List Bool) :
    (Turing.initList bitReader bs).stk Stack.inp = bs := rfl

theorem initList_out (bs : List Bool) :
    (Turing.initList bitReader bs).stk Stack.out = [] := by
  simp [Turing.initList, bitReader]

/-- **The `Program` initialization path is the stage's entry configuration.** -/
theorem initList_eq (bs : List Bool) :
    Turing.initList bitReader bs = bitCfg .start .first bs [] := by
  have h : Turing.initList bitReader bs
      = TM2.Cfg.mk (some BitLabel.first) BitState.start
        (Turing.initList bitReader bs).stk := rfl
  rw [h]
  show TM2.Cfg.mk (some BitLabel.first) BitState.start
      ((Turing.initList bitReader bs).stk)
    = TM2.Cfg.mk (some BitLabel.first) BitState.start
      (fun k => match k with | .inp => bs | .out => [])
  refine congrArg (TM2.Cfg.mk (some BitLabel.first) BitState.start) ?_
  funext k
  cases k
  · exact initList_inp bs
  · exact initList_out bs

end Silmaril.Proofs.Computability.Pds.Stage
