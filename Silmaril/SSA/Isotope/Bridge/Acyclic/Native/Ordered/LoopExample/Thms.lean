module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Loop.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopExample

/-! # Regression: a reachable loop whose back edge carries a request

`loop l sw` (`LoopExample.Defs`) is the native cyclic CFG entered with the
input `a`. Its header packet `x` is tested. On `inl` the body takes the back
edge with the request reply `s_l(x)` (a looping request); on `inr` it leaves
through the single exit with `x`. `swapBody` exchanges the back edge and
the exit.

- **`loop_native`**: `l ≤ l'` gives native ordered replay through the loop
  header (`LoopLe`) between the actual cyclic regions. It is one operand
  step in the body under the back-edge tag, lifted by the loop congruence;
- **`loop_valid`**: hence native ordered validity of the cyclic regions, for
  the same entry operand and exit;
- `body_strict` / `body_swap_not`: at the body level, `lo < hi` is strict and
  swapping the back edge with the exit is not native ordered replay. These
  come from equal runs with `PreTestKTreeReqExample.exitT`/`exitS`.

Not established: rejection of `loop hi ⊑ loop lo` or of the swapped loop as a
**whole loop**. That needs the outcomes of the contextual iterate in an
actual trace model, i.e. an adequacy lemma for `contextualLoop` in the
Kleisli model of `CObs` (relating it to finite `Tagged` runs, `Tagged.mem_iter`,
through the dispatcher's `caseWithContext` and `labelAppendSplit`), which is
not available. Body-level rejection does not imply whole-loop rejection.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))

theorem body_native {l l' : Lv} (h : l ≤ l') : ExitLe Δx (N :: outs) (body l).toSSA (body l').toSSA :=
  body_native_proof h

theorem body_strict : ¬ ExitLe Δx (N :: outs) (body .hi).toSSA (body .lo).toSSA := body_strict_proof

theorem body_swap_not (l l' : Lv) : ¬ ExitLe Δx (N :: outs) (body l).toSSA (swapBody l').toSSA :=
  body_swap_proof l l'

/-- **The label step lifts natively through the loop header.** -/
theorem loop_native {l l' : Lv} (h : l ≤ l') : LoopLe Δa outs (loop l false) (loop l' false) :=
  .loop entry (body l).toSSA_hasType (body l').toSSA_hasType (.exit (body_native h))

/-- **Native ordered validity of the cyclic regions.** -/
theorem loop_valid {l l' : Lv} (h : l ≤ l') :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (loopRegion_hasType' entry (body l).toSSA_hasType)
      (loopRegion_hasType' entry (body l').toSSA_hasType) :=
  FiniteExit.loop_valid_of_exitLe entry (body_native h)

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample
