module

import Silmaril.Sim.MaurerISA.Aliases.Thms

/-! Closed checks for the decoded instructions, full input identity and strict replies. -/

namespace Silmaril.Sim.MaurerISA.RV64.Aliases

open Silmaril.RiscV.Ext

example : decode 0x00000013 = some addi := by decide
example : decode 0x0000001b = some addiw := by decide

private def zero : MState := ⟨⟨fun _ => 0, 0⟩, ⟨[], ∅⟩⟩
private def input : Memory MState Outcome := store (.live zero)
private def output : Memory MState Outcome := store (.live { zero with core.pc := 4 })
private def stopped : Memory MState Outcome := store (.halt zero .stopped)

private theorem live_reply : isa.decoded.reply addi input = true :=
  reply_eq isa.step addi input

example : (isa.indexedLeast addi input).step addiw input = none :=
  (regression input).1

example : ObservesOne (isa.decodedLeast addi input) addiw input output true :=
  live_reply ▸ (regression input).2.1

example : ObservesOne (isa.indexedLeast addi input) addi input output true :=
  live_reply ▸ (regression input).2.2.1

example : ObservesOne (isa.decodedLeast addi input) addi input output true :=
  live_reply ▸ (regression input).2.2.2

-- A different incoming bit is a different input even though ADDI ignores it.
example : (isa.decodedLeast addi input).step addiw (pack (.live zero) false) = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun t e =>
    Bool.noConfusion (congrArg bit ((isa.decodedLeast_step_iff _ _ _ _ t).mp e).2.1)

-- EBREAK is defined with a false reply. At a stopped input it agrees with ADDI
-- locally, but that agreement cannot make it an alias.
example : ObservesOne (isa.decodedLeast .ebreak input) .ebreak input stopped false :=
  (show isa.decoded.reply .ebreak input = false from reply_eq isa.step .ebreak input) ▸
    isa.decodedLeast_exact .ebreak .ebreak input rfl

example : isa.decoded.step addi stopped = isa.decoded.step .ebreak stopped := rfl

example : (isa.decodedLeast addi stopped).step .ebreak stopped = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun t e => Bool.noConfusion (congrArg bit
    ((isa.decoded_op_eq_iff _ _).mp ((isa.decodedLeast_step_iff _ _ _ _ t).mp e).1 input))

end Silmaril.Sim.MaurerISA.RV64.Aliases
