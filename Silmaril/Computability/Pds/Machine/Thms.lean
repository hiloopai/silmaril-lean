module

public import Silmaril.Computability.Pds.Machine.Defs
import Silmaril.Proofs.Computability.Pds.Machine

public section

namespace Silmaril.Computability.Pds.Machine

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Turing

/-! ## One transition

The three transition lemmas are what a composition uses: they pin the machine's behaviour on
each token, with the remainder left on the input stack. -/

theorem step_u (v : Option Tok) (ts : List Tok) (acc : List Unit) :
    TM2.step program (cfgAt v (.u :: ts) acc) = some (cfgAt (some Tok.u) ts (() :: acc)) :=
  Proofs.Computability.Pds.Machine.step_u v ts acc

theorem step_halt (v : Option Tok) (t : Tok) (ht : t ≠ Tok.u) (ts : List Tok)
    (acc : List Unit) :
    TM2.step program (cfgAt v (t :: ts) acc) = some (haltCfg (some t) ts acc) :=
  Proofs.Computability.Pds.Machine.step_halt v t ht ts acc

theorem step_nil (v : Option Tok) (acc : List Unit) :
    TM2.step program (cfgAt v [] acc) = some (haltCfg none [] acc) :=
  Proofs.Computability.Pds.Machine.step_nil v acc

theorem halted_haltCfg (v : Option Tok) (ts : List Tok) (acc : List Unit) :
    halted (haltCfg v ts acc) = true :=
  Proofs.Computability.Pds.Machine.halted_haltCfg v ts acc

theorem accepted_haltCfg (v : Option Tok) (ts : List Tok) (acc : List Unit) :
    accepted (haltCfg v ts acc) = (v == some Tok.s) :=
  Proofs.Computability.Pds.Machine.accepted_haltCfg v ts acc

/-! ## Correctness against the encoded decoder -/

/-- **The reader's output on a terminated number.** Exactly `n + 1` label transitions; the
number in unary on the output stack, above whatever was already there; the **unconsumed
suffix on the input stack**, which is what makes the stage composable; and `Tok.s` in the
state, the accept condition. Checked against
[the encoded topic's](../Encode/Defs.lean) `decNat`. -/
theorem natReader_success (ts : List Tok) (n : Nat) (rest : List Tok) (acc : List Unit)
    (h : decNat ts = some (n, rest)) :
    stepsN (n + 1) (config ts acc)
      = some (haltCfg (some Tok.s) rest (List.replicate n () ++ acc)) :=
  Proofs.Computability.Pds.Machine.natReader_success ts n rest acc h

/-- The same from any incoming state, which is what a composed stage hands over. -/
theorem natReader_success_at (ts : List Tok) (n : Nat) (rest : List Tok) (acc : List Unit)
    (v : Option Tok) (h : decNat ts = some (n, rest)) :
    stepsN (n + 1) (cfgAt v ts acc)
      = some (haltCfg (some Tok.s) rest (List.replicate n () ++ acc)) :=
  Proofs.Computability.Pds.Machine.natReader_success_at ts n rest acc v h

/-- The transitions the reader takes: the leading ticks, and the token that stops it. -/
theorem runLength_le (ts : List Tok) : runLength ts ≤ ts.length + 1 :=
  Proofs.Computability.Pds.Machine.runLength_le ts

/-- **The reader halts and agrees with the decoder** — on valid and malformed input
alike. -/
theorem natReader_run (ts : List Tok) (acc : List Unit) :
    ∃ c, stepsN (runLength ts) (config ts acc) = some c ∧ halted c = true ∧
      (accepted c = true ↔ (decNat ts).isSome = true) :=
  Proofs.Computability.Pds.Machine.natReader_run ts acc

/-- **The numerical transition bound.** Whatever the input — a terminated number, a
truncated run of ticks, a wrong tag, the empty string — the machine halts within
`|input| + 1` label transitions, and accepts exactly when the decoder succeeds. -/
theorem natReader_steps_le (ts : List Tok) (acc : List Unit) :
    ∃ (k : Nat) (c : TM2.Cfg alphabet Label (Option Tok)), k ≤ ts.length + 1 ∧
      stepsN k (config ts acc) = some c ∧ halted c = true ∧
      (accepted c = true ↔ (decNat ts).isSome = true) :=
  Proofs.Computability.Pds.Machine.natReader_steps_le ts acc

/-- On a terminated number the count is the number plus one, hence within the input
length plus one. -/
theorem natReader_success_steps {ts : List Tok} {n : Nat} {rest : List Tok}
    (h : decNat ts = some (n, rest)) : n + 1 ≤ ts.length + 1 :=
  Proofs.Computability.Pds.Machine.natReader_success_steps h

/-! ## The coding of tokens into bits

`UniformHaltingClock.Program` takes its input through `Bool ≃ Γ k₀`, so a `Program`-level
composition needs the token string as bits. This is the fixed coding, with its roundtrip and
its length bound; the bit-pair decoding **stage** is not built here. -/

/-- **The coding roundtrip.** -/
theorem bitsToken_tokenBits (ts : List Tok) : bitsToken (tokensBits ts) = some ts :=
  Proofs.Computability.Pds.Machine.bitsToken_tokenBits ts

/-- **Two bits per token**, so a bound polynomial in the token length is polynomial in the
bit length. -/
theorem length_tokensBits (ts : List Tok) : (tokensBits ts).length = 2 * ts.length :=
  Proofs.Computability.Pds.Machine.length_tokensBits ts

end Silmaril.Computability.Pds.Machine
