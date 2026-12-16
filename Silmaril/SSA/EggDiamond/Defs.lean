module

public import Silmaril.SSA.PureEqSimulation.Thms
import Silmaril.SSA.PureEq.Json.Elab

/-!
# An external certificate for the selected arm of a pure SSA diamond

This original client uses the public algebraic simulation bridge.
See `NOTICES/KrishnaswamiSSA` for Neel Krishnaswami's SSA attribution.
-/

@[expose] public section
namespace Silmaril.SSA.EggDiamond

open PureEqSimulation PureEqSimulation.Example

/-- Both expressions use the independently declared 8-bit slots of the bridge example.
Neither endpoint, the signature nor the premise comes from JSON. -/
def goal : PureEq.Equation slots :=
  ⟨blend (scale (.binary .add a (.binary .xor b b))) a, blend (scale b) b⟩

/-- Keep the xor on the false arm. Only selection of the true arm requires `a = b`. -/
def graphs {W : Type} (guard : Bool × Inputs slots → W → Prop) :=
  diamond goal (.binary .xor a b) (.wire id) guard

/-- Untrusted data produced by `ssa-egg request`. -/
def exported : PureEq.Certificate := pure_eq_json% "../../../examples/ssa/pure-eq/guarded.json"

end Silmaril.SSA.EggDiamond
