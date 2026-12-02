module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Defs

/-! # Outward endpoints of ranked flat tables

`FlatLetCase.compileReachable` expands a typed flat table whose entry reaches
only ranked rows (`entryCheck`; unreachable rows, even cyclic ones, are not
inspected) into existing structured acyclic code. `entryEndpoint` writes
that code as an outward ΛSSA endpoint at exit `0`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

universe u v

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {blocks exits n : Nat} {β : BoundCtx τ n} {R : Fin blocks → τ} {D : Fin exits → τ}
  {g : FiniteCFG Φ blocks exits n}

/-- The endpoint written from the reachable expansion of a typed flat table. -/
def entryEndpoint (w : Witness g β R D) (ranked : entryCheck g = true) :
    Native.Endpoint Φ β (Region.packedExitType (List.ofFn D)) :=
  (compileReachable w ranked).endpoint

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
