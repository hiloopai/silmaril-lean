module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Typed.Example

/-! # Outward ΛSSA programs with a sum inside a pure product result

- `retest_join`: the written `retest` region binds the request by a
  one-block CFG.
- `retest_validAt`: querying `p(x)` again after the request is valid against
  reusing the first answer, as native ΛSSA endpoints (from
  `ShapedExample.retest_equiv` through `Code.endpoint_validAt_iff`).
- `fwd_not_validAt`: forwarding the nested payload is not valid against
  forwarding the other component (from `ShapedExample.fwd_separates_native`).
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.TypedExample

open LetCase.Structural.Finite.Stop.PureAtom (PureSum)
open LetCase.Structural.Finite.Stop.PureAtom.ShapedExample (SOp)

theorem pureSum : PureSum (α := Unit) (Φ := SOp) false := pureSum_proof

theorem retest_join :
    ∃ (a : LambdaSSA.Tm SOp) (e : Region SOp) (b : Fin 1 → Region SOp),
      retestE.region = .let₂ a (.cfg e 1 b) :=
  retest_join_proof

theorem retest_validAt : retestE.ValidAt false retestSameE := retest_validAt_proof

theorem fwd_not_validAt : ¬ fwdE.ValidAt false fwdAE := fwd_not_validAt_proof

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.TypedExample
