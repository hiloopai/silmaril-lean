module

public import Silmaril.Sim.MaurerISA.Defs
public import Silmaril.Semantics.MaurerUB.Defs

/-! Executable instruction masks on a fixed decoded alphabet. -/

@[expose] public section

namespace Silmaril.Sim.MaurerISA.Bridge

open Silmaril.Semantics
variable {α σ ω : Type} (D : Bridge α σ ω)

/-- Retain instruction identities as operation indices, even for instructions
with the same effect. Each index names the original total update. -/
def indexed : MaurerUB.Machine where
  computer := { MaurerUB.Computer.total D.decoded.computer with
    Op := α, step := MaurerWP.total D.decoded.step }
  memory_nonempty := D.decoded.memory_nonempty
  A := α
  interp a := (a, true)
  encode := D.decoded.encode
  encode_injective := D.decoded.encode_injective
  reply_valid := D.decoded.reply_valid

/-- Executable version of the whole-instruction UB mask. -/
def fragment (enabled : α → Bool) : MaurerUB.Machine :=
  D.indexed.withStep fun a v => if enabled a then some (D.decoded.step a v) else none

end Silmaril.Sim.MaurerISA.Bridge
