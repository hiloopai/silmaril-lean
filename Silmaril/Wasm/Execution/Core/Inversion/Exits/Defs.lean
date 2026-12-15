module

public import Silmaril.Wasm.Execution.Core.Inversion.Defs

/-! # Bodies that leave a label only with a Core result -/

@[expose] public section
namespace Silmaril.Wasm.Execution.Core

/-- Every reachable exit of the enclosing label is a result. Internal
branches and calls are allowed. This places no condition on divergence
or stuck states from which the label cannot exit. -/
def ResultExits {H : Type} (P : Numerics.Profile) (host : HostSemantics H)
    (n : Nat) (src : Config H) : Prop :=
  ∀ {c : Config H} {out : List Admin}, Steps P host src c → LabelExit n [] c.code out →
    ∃ r : Result, c.code = r.toAdmin

end Silmaril.Wasm.Execution.Core
