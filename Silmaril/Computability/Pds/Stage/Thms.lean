module

public import Silmaril.Computability.Pds.Stage.Defs
import Silmaril.Proofs.Computability.Pds.Stage

public section

namespace Silmaril.Computability.Pds.Stage

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Turing

/-! ## Exact-step runs compose

The sequencing lemma, for an arbitrary machine over arbitrary finite stacks. This is the
reusable part: any stage of any `Turing.TM2` program can be chained with it, including a
stage run repeatedly, which is what a length-prefixed list loop is. -/

section Generic

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
variable {M : Λ → TM2.Stmt Γ Λ σ}

theorem runSteps_zero (c : TM2.Cfg Γ Λ σ) : runSteps M 0 c = some c :=
  Proofs.Computability.Pds.Stage.runSteps_zero c

theorem runSteps_succ (k : Nat) (c : TM2.Cfg Γ Λ σ) :
    runSteps M (k + 1) c = (TM2.step M c).bind (runSteps M k) :=
  Proofs.Computability.Pds.Stage.runSteps_succ k c

theorem runSteps_succ_right (k : Nat) (c : TM2.Cfg Γ Λ σ) :
    runSteps M (k + 1) c = (runSteps M k c).bind (TM2.step M) :=
  Proofs.Computability.Pds.Stage.runSteps_succ_right k c

theorem RunsTo.refl (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : RunsTo M 0 c c :=
  Proofs.Computability.Pds.Stage.RunsTo.refl M c

theorem RunsTo.one {c c' : TM2.Cfg Γ Λ σ} (h : TM2.step M c = some c') : RunsTo M 1 c c' :=
  Proofs.Computability.Pds.Stage.RunsTo.one h

/-- **Sequencing: runs compose and their exact step counts add.** -/
theorem RunsTo.trans {k m : Nat} {c c' c'' : TM2.Cfg Γ Λ σ} (h₁ : RunsTo M k c c')
    (h₂ : RunsTo M m c' c'') : RunsTo M (k + m) c c'' :=
  Proofs.Computability.Pds.Stage.RunsTo.trans h₁ h₂

/-- **A halted run is exact**: one transition past the halt is not available. -/
theorem runSteps_halt {k : Nat} {c c' : TM2.Cfg Γ Λ σ} (h : runSteps M k c = some c')
    (hh : Halted M c') : runSteps M (k + 1) c = none :=
  Proofs.Computability.Pds.Stage.runSteps_halt h hh

end Generic

/-! ## The bit reader's transitions -/

theorem step_first_cons (s : BitState) (b : Bool) (bs : List Bool) (acc : List Unit) :
    TM2.step bitProgram (bitCfg s .first (b :: bs) acc)
      = some (bitCfg (.got b) .second bs acc) :=
  Proofs.Computability.Pds.Stage.step_first_cons s b bs acc

theorem step_first_nil (s : BitState) (acc : List Unit) :
    TM2.step bitProgram (bitCfg s .first [] acc) = some (bitHalt .reject [] acc) :=
  Proofs.Computability.Pds.Stage.step_first_nil s acc

theorem step_second_unit (bs : List Bool) (acc : List Unit) :
    TM2.step bitProgram (bitCfg (.got false) .second (false :: bs) acc)
      = some (bitCfg .start .first bs (() :: acc)) :=
  Proofs.Computability.Pds.Stage.step_second_unit bs acc

theorem step_second_term (bs : List Bool) (acc : List Unit) :
    TM2.step bitProgram (bitCfg (.got false) .second (true :: bs) acc)
      = some (bitHalt .accept bs acc) :=
  Proofs.Computability.Pds.Stage.step_second_term bs acc

theorem halted_bitHalt (s : BitState) (bs : List Bool) (acc : List Unit) :
    Halted bitProgram (bitHalt s bs acc) :=
  Proofs.Computability.Pds.Stage.halted_bitHalt s bs acc

/-! ## One iteration, and the loop run to its continuation -/

/-- **One `u` pair costs exactly two transitions**, pushes a tick, and returns to the loop
label — not halted, so it composes. -/
theorem bitReader_unit (bs : List Bool) (acc : List Unit) :
    RunsTo bitProgram 2 (bitCfg .start .first (false :: false :: bs) acc)
      (bitCfg .start .first bs (() :: acc)) :=
  Proofs.Computability.Pds.Stage.bitReader_unit bs acc

/-- **The loop, run to its continuation.** `n` ticks cost exactly `2 * n` transitions and
leave the machine at the loop label with the rest of the input and `n` ticks on the output
stack. Proved by iterating `bitReader_unit` through `RunsTo.trans`, so the sequencing lemma
is load-bearing rather than decorative. -/
theorem bitReader_ticks (n : Nat) (bs : List Bool) (acc : List Unit) :
    RunsTo bitProgram (2 * n)
      (bitCfg .start .first (tokensBits (List.replicate n Tok.u) ++ bs) acc)
      (bitCfg .start .first bs (List.replicate n () ++ acc)) :=
  Proofs.Computability.Pds.Stage.bitReader_ticks n bs acc

/-! ## Correctness and bounds -/

/-- **The exact transition count on a terminated number**: `2 * n + 2`, with the number in
unary on the output stack and the **encoded** remainder on the input stack. -/
theorem bitReader_success {bs : List Bool} {n : Nat} {rest : List Bool} (acc : List Unit)
    (h : decNatBits bs = some (n, rest)) :
    runSteps bitProgram (2 * n + 2) (bitCfg .start .first bs acc)
      = some (bitHalt .accept rest (List.replicate n () ++ acc)) :=
  Proofs.Computability.Pds.Stage.bitReader_success bs.length bs le_rfl n rest acc h

/-- **The reader halts, and accepts exactly when the specification succeeds** — on
terminated, truncated, odd and malformed input alike. -/
theorem bitReader_halts (bs : List Bool) (acc : List Unit) :
    ∃ c, runSteps bitProgram (bitRunLength bs) (bitCfg .start .first bs acc) = some c ∧
      Halted bitProgram c ∧ (bitAccepted c = true ↔ (decNatBits bs).isSome = true) :=
  Proofs.Computability.Pds.Stage.bitReader_halts bs.length bs le_rfl acc

/-- **The linear transition bound**: at most `|bits| + 2`. -/
theorem bitRunLength_le (bs : List Bool) : bitRunLength bs ≤ bs.length + 2 :=
  Proofs.Computability.Pds.Stage.bitRunLength_le bs.length bs le_rfl

/-- The halting run, with its bound, in one statement. -/
theorem bitReader_steps_le (bs : List Bool) (acc : List Unit) :
    ∃ (k : Nat) (c : TM2.Cfg bitAlphabet BitLabel BitState), k ≤ bs.length + 2 ∧
      runSteps bitProgram k (bitCfg .start .first bs acc) = some c ∧
      Halted bitProgram c ∧ (bitAccepted c = true ↔ (decNatBits bs).isSome = true) := by
  obtain ⟨c, hrun, hhalt, hacc⟩ := bitReader_halts bs acc
  exact ⟨bitRunLength bs, c, bitRunLength_le bs, hrun, hhalt, hacc⟩

/-! ## The same decoder outcome as the token stage -/

/-- **The bit-level specification is the encoded decoder, through the coding.** -/
theorem decNatBits_tokensBits (ts : List Tok) :
    decNatBits (tokensBits ts) = (decNat ts).map fun p => (p.1, tokensBits p.2) :=
  Proofs.Computability.Pds.Stage.decNatBits_tokensBits ts

/-- **The Boolean-input stage produces the same outcome as
[the token stage](../Machine/Defs.lean)**: the same number of ticks on the output stack, the
remainder of the token stage re-encoded on the input stack — at `2 * n + 2` transitions
instead of `n + 1`, two per token. -/
theorem bit_token_agree {ts : List Tok} {n : Nat} {rest : List Tok} (acc : List Unit)
    (h : decNat ts = some (n, rest)) :
    runSteps bitProgram (2 * n + 2) (bitCfg .start .first (tokensBits ts) acc)
        = some (bitHalt .accept (tokensBits rest) (List.replicate n () ++ acc)) ∧
      Machine.stepsN (n + 1) (Machine.config ts acc)
        = some (Machine.haltCfg (some Tok.s) rest (List.replicate n () ++ acc)) := by
  refine ⟨bitReader_success acc ?_, Machine.natReader_success ts n rest acc h⟩
  rw [decNatBits_tokensBits, h]
  rfl

/-! ## The `Program` initialization path

The stage's input alphabet **is** `Bool`, so `Turing.initList` — the configuration the
`Program` wrapper starts a machine in, with `inputSymbol` the identity — is literally the
stage's entry configuration. No number-to-bits adapter is involved, and none is claimed:
`Complexity.InputEncoding` turns a *number* into a word, and `Nat.bits` is not onto
`List Bool`. -/

theorem initList_eq (bs : List Bool) :
    Turing.initList bitReader bs = bitCfg .start .first bs [] :=
  Proofs.Computability.Pds.Stage.initList_eq bs

theorem initList_inp (bs : List Bool) :
    (Turing.initList bitReader bs).stk Stack.inp = bs :=
  Proofs.Computability.Pds.Stage.initList_inp bs

theorem initList_out (bs : List Bool) :
    (Turing.initList bitReader bs).stk Stack.out = [] :=
  Proofs.Computability.Pds.Stage.initList_out bs

/-- **The stage, from the `Program` initialization path.** -/
theorem bitReader_success_initList {bs : List Bool} {n : Nat} {rest : List Bool}
    (h : decNatBits bs = some (n, rest)) :
    runSteps bitProgram (2 * n + 2) (Turing.initList bitReader bs)
      = some (bitHalt .accept rest (List.replicate n ())) := by
  rw [initList_eq]
  simpa using bitReader_success [] h

end Silmaril.Computability.Pds.Stage
