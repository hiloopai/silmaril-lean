module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Fifo.Defs
public import Silmaril.X86.MemoryModel.SparcTsoSC.ProgramOrder.Defs

/-!
# SC runs as immediately flushed `P_TSO` linearisations: definitions

* `immActs es`: the actions of the SC trace `es` with every write flushed right after
  it is buffered (`flushImm` without thread tags): `load ↦ x = v`,
  `store ↦ x̄ := v, x := v`, `fence ↦ δ`.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso

universe u

variable {Tid Addr Val : Type u}

/-- The immediately flushed actions of an SC trace. -/
def immActs (es : List (Silmaril.Memory.Event Tid Addr Val)) : List (Act Addr Val) :=
  es.flatMap fun e => (flushImm e).map Prod.snd


end Silmaril.X86.MemoryModel.SparcTsoSC
