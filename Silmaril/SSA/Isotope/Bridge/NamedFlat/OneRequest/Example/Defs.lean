module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Example.Defs

/-! # A named RTL table polling three times per cycle

`pollRTL3` is a named cyclic RTL table over registers `Nat`, labels `Nat` and
the primitive `poll`. It has blocks `0, 1, 2` and exit label `3`. Each block
does `r1 := poll(())` and cases on `r1`. On `inl` it jumps to the next block
with `()`. On `inr r3` it jumps to the exit with `r3`. The entry jumps to
block `0` with `()`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.OneRequestExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)

/-- `r1 := poll(()); case r1 {r2 ⇒ br next ()} {r3 ⇒ br 3 r3}`. -/
def pollRTLBlock (next : Nat) : CFG.Block Nat Nat PollOp :=
  ⟨0, .let1 1 (.app .poll .unit) (.term (.case (.val (.var 1)) 2 (.br next .unit) 3 (.br 3 (.var 3))))⟩

/-- Three polling blocks in a cycle `0 → 1 → 2 → 0`. -/
def pollRTL3 : CFG Nat Nat PollOp :=
  ⟨.term (.br 0 .unit), [(0, pollRTLBlock 1), (1, pollRTLBlock 2), (2, pollRTLBlock 0)]⟩

end Silmaril.Isotope.Bridge.NamedFlat.OneRequestExample
