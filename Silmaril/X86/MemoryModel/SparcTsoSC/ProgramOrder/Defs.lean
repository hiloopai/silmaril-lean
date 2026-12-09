module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Concurrent.Defs
public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs

/-!
# SC bridge for the program-order denotation: definitions

Reads SC traces off the program-order denotation `P_PO` of Kavanagh–Brookes
(arXiv:1711.00931v4, §3.2; `Silmaril.Semantics.SparcTso.Cmd.ppo`).

* `scTraces S`: the SC traces that linearise some program order in `S`
  (`SCLinearization`). Thread identifiers are arbitrary: the denotation has none.
* `scRuns c h`: the traces of `P_PO(c)` that have an SC heap execution
  (`Silmaril.Memory.SC.Step`) from the total heap `h`.

Only finite pomsets have SC linearisations, so infinite `while` unrollings
contribute no traces; non-termination is outside this interface.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso

universe u v

variable {Tid : Type v} {Addr Val : Type u}

/-- SC traces that linearise some program order of `S`. -/
def scTraces (S : Set (TPomset Addr Val)) : Set (List (Silmaril.Memory.Event Tid Addr Val)) :=
  {es | ∃ P ∈ S, Nonempty (SCLinearization P es)}

/-- SC runs of a command from the total heap `h`: traces of `P_PO(c)` executable under SC. -/
def scRuns [DecidableEq Addr] (c : Cmd Addr Val) (h : Addr → Val) :
    Set (List (Silmaril.Memory.Event Tid Addr Val)) :=
  {es | es ∈ scTraces c.ppo ∧ ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h'}

end Silmaril.X86.MemoryModel.SparcTsoSC
