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

No categorical statement is made. The missing piece is a cyclic native
denotation lemma relating the categorical (Elgot) region arrow of such a
table to a finite residual, e.g. a LetIter fixpoint certificate in the
sense of `ANF.Unfold.unfold_validAt_iff` for a flat-to-LetIter translation.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open LambdaSSA.Semantics.Interaction (Primitive region)

theorem unranked : entryCheck (loopT Unit) = false := unranked_proof

theorem run {F : Type → Type} {Φ α : Type} (raw : Primitive F Φ α) (env : LambdaSSA.Semantics.Env α) :
    region raw env (loopT Φ).erase = pure (0, .unit) :=
  run_proof raw env

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
