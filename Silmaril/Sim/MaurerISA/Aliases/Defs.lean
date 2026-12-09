module

public import Silmaril.Sim.MaurerISA.RV64.Defs
public import Silmaril.Semantics.MaurerUB.Refinement.Defs

/-! A strict one-instruction request, minimized with two choices of operation identity. -/

@[expose] public section

namespace Silmaril.Sim.MaurerISA

open Silmaril.Semantics

namespace Bridge

variable {α σ ω : Type} (D : Bridge α σ ω) (a : α) (v : Memory σ ω)

/-- Require the exact decoded output, including the reply cell. -/
def singleRequest : Unit → MaurerWP.Request α (Memory σ ω) :=
  fun _ => ⟨[a], v, fun t => t = D.decoded.step a v⟩

noncomputable def indexedLeast := D.indexed.least (D.singleRequest a v)

noncomputable def decodedLeast := (MaurerUB.Machine.total D.decoded).least (D.singleRequest a v)

end Bridge

/-- Both strict observations must succeed, even when the reply is false. -/
def ObservesOne (H : MaurerUB.Machine) (a : H.A) (v t : H.State) (r : Bool) : Prop :=
  H.run [a] v = some t ∧ H.replies [a] v = some [r]

namespace RV64.Aliases

open Silmaril.RiscV.Ext

def addi : Instr := .ofBase (.imm .add 0 0 0)
def addiw : Instr := .compute (.addiw 0 0 0)

end RV64.Aliases
end Silmaril.Sim.MaurerISA
