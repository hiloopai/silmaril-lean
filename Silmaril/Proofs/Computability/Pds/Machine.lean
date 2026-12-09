module

public import Silmaril.Computability.Pds.Machine.Defs
public import Silmaril.Proofs.Computability.Pds.Checker

public section

namespace Silmaril.Proofs.Computability.Pds.Machine

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Turing

/-! ## Lists of units are determined by their length

The output stack carries a number in unary, so its contents are its length. -/

theorem unit_list_eq : ∀ (l m : List Unit), l.length = m.length → l = m := by
  intro l
  induction l with
  | nil => intro m h; cases m with
    | nil => rfl
    | cons b m => simp at h
  | cons a l ih =>
    intro m h
    cases m with
    | nil => simp at h
    | cons b m =>
      obtain rfl : a = () := rfl
      obtain rfl : b = () := rfl
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [ih m h]

/-! ## One transition

The stack-update chains the step function produces are equal to the stage's own
configurations; everything else reduces definitionally. -/

theorem update_inp (v : Option Tok) (ts ts' : List Tok) (acc : List Unit) :
    Function.update (cfgAt v ts acc).stk Stack.inp ts' = (cfgAt v ts' acc).stk := by
  funext k
  cases k
  · show (if h : Stack.inp = Stack.inp then _ else _) = _
    simp [cfgAt]
  · show (if h : Stack.out = Stack.inp then _ else _) = _
    simp [cfgAt]

theorem update_out (v : Option Tok) (ts : List Tok) (acc acc' : List Unit) :
    Function.update (cfgAt v ts acc).stk Stack.out acc' = (cfgAt v ts acc').stk := by
  funext k
  cases k
  · show (if h : Stack.inp = Stack.out then _ else _) = _
    simp [cfgAt]
  · show (if h : Stack.out = Stack.out then _ else _) = _
    simp [cfgAt]

theorem step_u (v : Option Tok) (ts : List Tok) (acc : List Unit) :
    TM2.step program (cfgAt v (.u :: ts) acc) = some (cfgAt (some Tok.u) ts (() :: acc)) := by
  show some (TM2.Cfg.mk (some Label.scan) (some Tok.u)
      (Function.update (Function.update (cfgAt v (.u :: ts) acc).stk Stack.inp ts)
        Stack.out (() :: acc))) = some (cfgAt (some Tok.u) ts (() :: acc))
  rw [update_inp, update_out]
  rfl

theorem step_halt_tok : ∀ (t : Tok) (_ : t ≠ Tok.u) (v : Option Tok) (ts : List Tok)
    (acc : List Unit),
    TM2.step program (cfgAt v (t :: ts) acc) = some (haltCfg (some t) ts acc) := by
  intro t ht v ts acc
  cases t with
  | u => exact absurd rfl ht
  | s =>
    show some (TM2.Cfg.mk none (some Tok.s)
        (Function.update (cfgAt v (Tok.s :: ts) acc).stk Stack.inp ts)) = _
    rw [update_inp]
    rfl
  | l =>
    show some (TM2.Cfg.mk none (some Tok.l)
        (Function.update (cfgAt v (Tok.l :: ts) acc).stk Stack.inp ts)) = _
    rw [update_inp]
    rfl
  | r =>
    show some (TM2.Cfg.mk none (some Tok.r)
        (Function.update (cfgAt v (Tok.r :: ts) acc).stk Stack.inp ts)) = _
    rw [update_inp]
    rfl

theorem step_halt (v : Option Tok) (t : Tok) (ht : t ≠ Tok.u) (ts : List Tok)
    (acc : List Unit) :
    TM2.step program (cfgAt v (t :: ts) acc) = some (haltCfg (some t) ts acc) :=
  step_halt_tok t ht v ts acc

theorem step_nil (v : Option Tok) (acc : List Unit) :
    TM2.step program (cfgAt v [] acc) = some (haltCfg none [] acc) := by
  show some (TM2.Cfg.mk none none
      (Function.update (cfgAt v ([] : List Tok) acc).stk Stack.inp [])) = _
  rw [update_inp]
  rfl

theorem halted_haltCfg (v : Option Tok) (ts : List Tok) (acc : List Unit) :
    halted (haltCfg v ts acc) = true := by
  simp [halted, haltCfg, TM2.step]

theorem accepted_haltCfg (v : Option Tok) (ts : List Tok) (acc : List Unit) :
    accepted (haltCfg v ts acc) = (v == some Tok.s) := by
  simp [accepted, haltCfg]

/-! ## The run -/

theorem stepsN_one_halt (v : Option Tok) (ts : List Tok) (acc : List Unit)
    {c : TM2.Cfg alphabet Label (Option Tok)}
    (h : TM2.step program c = some (haltCfg v ts acc)) :
    stepsN 1 c = some (haltCfg v ts acc) := by
  rw [stepsN, h]
  rfl

/-- **The reader's output on a terminated number**: exactly `n + 1` transitions, the number
in unary on the output stack, and the unconsumed suffix on the input stack. This is what
makes the stage composable. -/
theorem natReader_success_at : ∀ (ts : List Tok) (n : Nat) (rest : List Tok)
    (acc : List Unit) (v : Option Tok), decNat ts = some (n, rest) →
      stepsN (n + 1) (cfgAt v ts acc)
        = some (haltCfg (some Tok.s) rest (List.replicate n () ++ acc)) := by
  intro ts
  induction ts with
  | nil => intro n rest acc v h; simp [decNat] at h
  | cons t ts ih =>
    intro n rest acc v h
    cases t with
    | u =>
      rw [decNat] at h
      cases hd : decNat ts with
      | none => rw [hd] at h; simp at h
      | some p =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hn, hrest⟩ := h
        subst hrest
        subst hn
        have hstep : stepsN (p.1 + 1 + 1) (cfgAt v (Tok.u :: ts) acc)
            = stepsN (p.1 + 1) (cfgAt (some Tok.u) ts (() :: acc)) := by
          rw [stepsN, step_u]
          rfl
        rw [hstep, ih p.1 p.2 (() :: acc) (some Tok.u) hd,
          show List.replicate p.1 () ++ (() :: acc) = List.replicate (p.1 + 1) () ++ acc from
            unit_list_eq _ _ (by
              simp only [List.length_append, List.length_replicate, List.length_cons]
              omega)]
    | s =>
      rw [decNat] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hn, hrest⟩ := h
      subst hn
      subst hrest
      rw [stepsN_one_halt _ _ _ (step_halt v Tok.s (by simp) ts acc)]
      simp
    | l => exact absurd h (by simp [decNat])
    | r => exact absurd h (by simp [decNat])

/-- **The reader's output on a terminated number**, from the stage's entry configuration. -/
theorem natReader_success (ts : List Tok) (n : Nat) (rest : List Tok) (acc : List Unit)
    (h : decNat ts = some (n, rest)) :
    stepsN (n + 1) (config ts acc)
      = some (haltCfg (some Tok.s) rest (List.replicate n () ++ acc)) :=
  natReader_success_at ts n rest acc none h

theorem length_takeWhile_le : ∀ (l : List Tok) (p : Tok → Bool),
    (l.takeWhile p).length ≤ l.length := by
  intro l
  induction l with
  | nil => intro p; simp
  | cons a l ih =>
    intro p
    rw [List.takeWhile_cons]
    by_cases h : p a = true
    · simp only [h, ite_true, List.length_cons]
      have := ih p
      omega
    · simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ite_false, List.length_nil, List.length_cons]
      omega

theorem runLength_le (ts : List Tok) : runLength ts ≤ ts.length + 1 := by
  rw [runLength]
  have := length_takeWhile_le ts (fun t => t == Tok.u)
  omega

/-- **The reader halts, within `|input| + 1` transitions, and accepts exactly when the
decoder does** — on valid and malformed input alike. -/
theorem natReader_run_at : ∀ (ts : List Tok) (acc : List Unit) (v : Option Tok),
    ∃ c, stepsN (runLength ts) (cfgAt v ts acc) = some c ∧ halted c = true ∧
      (accepted c = true ↔ (decNat ts).isSome = true) := by
  intro ts
  induction ts with
  | nil =>
    intro acc v
    refine ⟨haltCfg none [] acc, ?_, halted_haltCfg _ _ _, ?_⟩
    · rw [show runLength ([] : List Tok) = 1 from rfl]
      exact stepsN_one_halt _ _ _ (step_nil v acc)
    · simp [accepted_haltCfg, decNat]
  | cons t ts ih =>
    intro acc v
    cases t with
    | u =>
      obtain ⟨c, hrun, hhalt, hacc⟩ := ih (() :: acc) (some Tok.u)
      refine ⟨c, ?_, hhalt, ?_⟩
      · have hlen : runLength (Tok.u :: ts) = runLength ts + 1 := by
          simp [runLength]
        rw [hlen, stepsN, step_u]
        simpa using hrun
      · rw [hacc, decNat]
        cases hd : decNat ts with
        | none => simp 
        | some p => simp 
    | s =>
      refine ⟨haltCfg (some Tok.s) ts acc, ?_, halted_haltCfg _ _ _, ?_⟩
      · rw [show runLength (Tok.s :: ts) = 1 from by simp [runLength]]
        exact stepsN_one_halt _ _ _ (step_halt v Tok.s (by simp) ts acc)
      · simp [accepted_haltCfg, decNat]
    | l =>
      refine ⟨haltCfg (some Tok.l) ts acc, ?_, halted_haltCfg _ _ _, ?_⟩
      · rw [show runLength (Tok.l :: ts) = 1 from by simp [runLength]]
        exact stepsN_one_halt _ _ _ (step_halt v Tok.l (by simp) ts acc)
      · simp [accepted_haltCfg, decNat]
    | r =>
      refine ⟨haltCfg (some Tok.r) ts acc, ?_, halted_haltCfg _ _ _, ?_⟩
      · rw [show runLength (Tok.r :: ts) = 1 from by simp [runLength]]
        exact stepsN_one_halt _ _ _ (step_halt v Tok.r (by simp) ts acc)
      · simp [accepted_haltCfg, decNat]

/-- **The reader halts and agrees with the decoder**, from the stage's entry
configuration. -/
theorem natReader_run (ts : List Tok) (acc : List Unit) :
    ∃ c, stepsN (runLength ts) (config ts acc) = some c ∧ halted c = true ∧
      (accepted c = true ↔ (decNat ts).isSome = true) :=
  natReader_run_at ts acc none

/-- **The numerical transition bound**: the reader halts within `|input| + 1` label
transitions, whatever the input. -/
theorem natReader_steps_le (ts : List Tok) (acc : List Unit) :
    ∃ (k : Nat) (c : TM2.Cfg alphabet Label (Option Tok)), k ≤ ts.length + 1 ∧
      stepsN k (config ts acc) = some c ∧ halted c = true ∧
      (accepted c = true ↔ (decNat ts).isSome = true) := by
  obtain ⟨c, hrun, hhalt, hacc⟩ := natReader_run ts acc
  exact ⟨runLength ts, c, runLength_le ts, hrun, hhalt, hacc⟩

/-- On a terminated number the transition count is the number itself plus one, which is at
most the input length plus one. -/
theorem natReader_success_steps {ts : List Tok} {n : Nat} {rest : List Tok}
    (h : decNat ts = some (n, rest)) : n + 1 ≤ ts.length + 1 := by
  have := Checker.decNat_rest_le h
  omega

/-! ## The coding of tokens into bits -/

theorem bitsToken_tokenBits : ∀ ts : List Tok, bitsToken (tokensBits ts) = some ts := by
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;>
      simp only [tokensBits, List.flatMap_cons, tokenBits, List.cons_append, List.nil_append,
        bitsToken] <;>
      simp only [show ts.flatMap tokenBits = tokensBits ts from rfl, ih, Option.map_some]

theorem length_tokenBits (t : Tok) : (tokenBits t).length = 2 := by cases t <;> rfl

/-- **The coding's length bound**: two bits per token. -/
theorem length_tokensBits (ts : List Tok) : (tokensBits ts).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [tokensBits, List.flatMap_cons, List.length_append, length_tokenBits,
      List.length_cons] at *
    omega

end Silmaril.Proofs.Computability.Pds.Machine
