module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Defs

/-! # A flat table with a reachable back edge and a bounded run

`loopT`: one row whose parameter has type `unit + unit`. On `inl` the row
jumps back to itself with `inr ()`; on `inr` it exits with `()`. The entry
jumps to the row with `inl ()`, so the back edge is reachable.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

def loopT (Φ : Type) : FiniteCFG Φ 1 1 0 :=
  ⟨.br 0 (.inl .unit), fun _ => .case (.bv 0) (.br 0 (.inr .unit)) (.br 1 .unit)⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
