module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic

/-! # A flat table with a reachable back edge and a bounded run

Operational evidence only:
- `unranked`: the entry does not pass `entryCheck` (the back edge is
  reachable), so `compileReachable` does not apply;
- `run`: under every raw primitive, the original erased run takes the back
  edge once and exits with `()` at outward position `0`: two unfoldings of
  the actual ITree iterator (`iterate_fixpoint`).

The categorical counterpart, by two Elgot unfoldings of the region arrow
to the finite residual `br 0 ()`, is in `Cyclic.Categorical`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open LambdaSSA.Semantics.Interaction (Primitive region)

theorem unranked : entryCheck (loopT Unit) = false := unranked_proof

theorem run {F : Type → Type} {Φ α : Type} (raw : Primitive F Φ α) (env : LambdaSSA.Semantics.Env α) :
    region raw env (loopT Φ).erase = pure (0, .unit) :=
  run_proof raw env

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
