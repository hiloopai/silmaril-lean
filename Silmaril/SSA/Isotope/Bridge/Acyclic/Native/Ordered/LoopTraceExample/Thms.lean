module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTrace.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTraceExample.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopExample.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.LoopTraceExample

/-! # Whole-loop separation of `LoopExample` in the trace model

The loops of `LoopExample`, entered with the input `a`, in the canonical
`CObs` trace model at a chosen test assignment, computed with
`loopRegion_mem_iff` (finite step traces of the packet state, the ambient
environment unchanged):

    loop l false : header x; case test(x) of inl => back s_l(x) | inr => exit x
    loop l true  : header x; case test(x) of inl => exit s_l(x) | inr => back x

**Swap, at the constantly-`false` test `δf`.**
- `loop_exit_mem`: the original loop exits at once with the entry packet and
  the empty log.
- `loop_swap_empty`: the swapped loop takes the back edge with the same
  packet at every step. It has **no finite run, hence no outcome** (not even
  a pending one). This is divergence: the absence of finite termination,
  not an observed value.
- **`loop_swap_not`**: hence the swapped loop is not native-ordered-valid
  below the original, for any labels.

**Strict labels, at the test `δc` (true exactly at the code `input 0`).** The
packet changes: from `a = input 0`, `test` takes the back edge with the reply
of `s_l(a)`; at the reply `unit` the test is false and the loop exits.
- `loopc_exit_mem`: `loop hi false` has the terminating outcome of one
  completed exchange `s_hi(input 0) = unit` (log `[ev hi]`), one back edge,
  then the exit with `unit`.
- `loopc_lo_not`: `loop lo false` has no outcome with that log: its first
  exchange is `s_p(input 0)` with `p ≤ lo`, so `p ≠ hi`.
- **`loop_strict`**: hence `loop hi ⊑ loop lo` fails as whole loops; with
  `loop_valid` this makes `lo < hi` strict at the whole-loop level.

These are statements about particular test assignments; no completeness for
cyclic regions is claimed.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample

open Silmaril.Semantics.NondeterministicTrace
open CategoryTheory
open LambdaSSA.Semantics.Categorical
open LetIter.Semantics.Categorical (ofTypeModel)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)

local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs Unit Sig))
local notation "MT" => ofTypeModel (CVal Unit Sig)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))

section Constant

attribute [local instance] fModel

/-- At `δf` the original loop exits at once with the entry packet. -/
theorem loop_exit (l : Lv) (ρ : ctxObj MT Δa.toList) :
    (.ok (labelInject MT 0 (L := outs) rfl (lookup MT 0 (Γ := Δa.toList) rfl ρ)), 1) ∈ Tagged.outcomes
      (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => N) (.br (ℓ := 0) rfl entry_hasType)
        (fun _ => (written l false).toSSA_hasType))) ρ) :=
  loop_exit_mem l ρ

/-- **Divergence**: at `δf` the swapped loop has no finite run, hence no
outcome. -/
theorem loop_swap_no_outcome (l : Lv) (ρ : ctxObj MT Δa.toList) (e) (w) :
    (e, w) ∉ Tagged.outcomes
      (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => N) (.br (ℓ := 0) rfl entry_hasType)
        (fun _ => (written l true).toSSA_hasType))) ρ) :=
  loop_swap_empty l ρ e w

end Constant

/-- **The whole-loop swap is rejected.** -/
theorem loop_swap_not (l l' : Lv) :
    ¬ Morphism.SSAIter.OrderedRegionValidity TEff.pure R (loopRegion_hasType' entry (body l).toSSA_hasType)
      (loopRegion_hasType' entry (swapBody l').toSSA_hasType) :=
  loop_swap_not_proof l l'

section Changing

attribute [local instance] cModel

/-- At `δc`, `loop hi` completes `s_hi(input 0) = unit`, takes one back edge
and exits with `unit`. -/
theorem loop_hi_exit :
    (.ok (labelInject MT 0 (L := outs) rfl (LetCase.Structural.Finite.Stop.PureAtom.Code.unit : CVal Unit Sig N)),
      FreeMonoid.of (ev .hi)) ∈ Tagged.outcomes
      (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => N) (.br (ℓ := 0) rfl entry_hasType)
        (fun _ => (written .hi false).toSSA_hasType))) ρ₀) :=
  loopc_exit_mem

/-- At `δc`, `loop lo` has no outcome with the log `[ev hi]`. -/
theorem loop_lo_not :
    (.ok (labelInject MT 0 (L := outs) rfl (LetCase.Structural.Finite.Stop.PureAtom.Code.unit : CVal Unit Sig N)),
      FreeMonoid.of (ev .hi)) ∉ Tagged.outcomes
      (kof (denoteRegion JT MT (.cfg (fun _ : Fin 1 => N) (.br (ℓ := 0) rfl entry_hasType)
        (fun _ => (written .lo false).toSSA_hasType))) ρ₀) :=
  loopc_lo_not

end Changing

/-- **`lo < hi` is strict for whole loops.** -/
theorem loop_strict :
    ¬ Morphism.SSAIter.OrderedRegionValidity TEff.pure R (loopRegion_hasType' entry (body .hi).toSSA_hasType)
      (loopRegion_hasType' entry (body .lo).toSSA_hasType) :=
  loop_strict_not_proof

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample
