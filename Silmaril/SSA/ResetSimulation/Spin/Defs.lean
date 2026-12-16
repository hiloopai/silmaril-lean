module

public import Silmaril.SSA.ResetSimulation.Cell.Thms
public import Silmaril.SSA.FixIgnores.HeapExample.Thms

/-! A new unbounded loop on Neel Krishnaswami's heap. -/

@[expose] public section

namespace SSA.ResetSimulation.Spin

open Ref SSA.Std Silmaril.SSA.FixIgnores.HeapExample

/-- Keep the argument and heap on the recursive edge. There is no entry prefix. -/
def repeatRound {N : Type} [DecidableEq N] [Infinite N] :
    RTm (model N) ctx (.prod label label) (.lab label) := .snd .stoup

end SSA.ResetSimulation.Spin
