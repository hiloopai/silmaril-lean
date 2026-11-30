module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs
public import Mathlib.Logic.Relation

/-! # Silent reachability in shared-store machines -/

@[expose] public section

namespace Silmaril.Semantics.Brookes.Divergence
universe u v x

/-- Reach a control by finitely many silent steps, including the empty path.
The same control path can run at any fixed store. -/
abbrev Machine.SilentReachable {Store : Type u} {X : Type x} {A : Type v}
    (p : Machine Store X A) : X → X → Prop :=
  Relation.ReflTransGen (fun x y => p.Steps x .silent y)

end Silmaril.Semantics.Brookes.Divergence
