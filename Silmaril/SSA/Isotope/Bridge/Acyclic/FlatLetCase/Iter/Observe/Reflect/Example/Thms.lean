module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Example.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Example

/-! # Regressions for the converse of cyclic observational soundness

A real counterexample outside the intended hypotheses:

- `vac_not_pureInhabited`, `vac_no_total`: the pure primitive
  `f : atom → empty` makes `PureInhabited` fail, and no choice is total.
- `vac_obsRuns`: so `inl ()` and `inr ()` have equal raw observations,
  vacuously.
- `vac_not_abortEquiv`: they are not `AbortEquiv`. The separating model is
  the Kleisli model of `CObs` with empty atoms, where `f` is the empty
  function. It is a model of the repaired class, so validity separates
  the two programs.
- `not_cyclicReflection`: hence `CyclicReflection` fails for this signature.
  Some inhabitation hypothesis such as `PureInhabited` is necessary.

The certified fragment on a genuine loop (`LoopExample.loop k1 k2`, which
iterates twice and exits with `k1(k2(x))`):

- `loop_obsRuns_nest12`: its raw observations equal those of the
  straight-line `k1(k2(x))`.
- `loop_not_obsRuns_nest21`: some total choice and separated environment
  give it raw observations different from `k2(k1(x))`. This is derived
  through `abortEquiv_iff_obsRuns_of_unfold` from the LetCase separation
  `order_separates_native`, not by computing either run.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ReflectExample

open LetCase.Structural.Finite.Stop.PureAtom (Choice ChoiceTotal PureInhabited)
open LetCase.Structural.Finite.Stop (Shape)
open LetCase.Structural.Finite.Stop.PureAtom.EffectExample (EOp oneAtom nest12 nest21 order_separates_native)
open LetCase.Structural.Finite.Stop.PureAtom.LoopExample (loop cert)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LetIter.Semantics.Categorical.Syntactic (abortEquiv_iff_repairedLocallySmallValidity)

theorem vac_not_pureInhabited : ¬ PureInhabited (α := Unit) (Φ := VOp) false :=
  fun h => by obtain ⟨s⟩ := h VOp.f rfl; nomatch s

theorem vac_no_total (ch : Choice Unit VOp) : ¬ ChoiceTotal false ch := vac_no_total_proof ch

theorem vac_obsRuns : ObsRuns (false : Bool) (BoundCtx.nil : BoundCtx (Ty Unit) 0) (.inl .unit : ITm Empty VOp 0) (.inr .unit)
    (.coprod .unit .unit) :=
  obsRuns_of_no_total vac_no_total

theorem vac_not_abortEquiv :
    ¬ LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (.inl .unit : ITm Empty VOp 0) (.inr .unit) (.coprod .unit .unit) :=
  vac_not_abortEquiv_proof

theorem not_cyclicReflection : ¬ CyclicReflection Unit VOp (false : Bool) :=
  fun h => vac_not_abortEquiv (h (.inl .unit) (.inr .unit) vac_obsRuns)

/-- The only declared-pure primitive of `EOp` at `false` is the test `s`. -/
theorem effect_pureInhabited : PureInhabited (α := Unit) (Φ := EOp) false := fun f hf => by
  cases f
  · exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])
  · exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])
  · exact ⟨Shape.inl Shape.unit⟩

theorem loop_obsRuns_nest12 :
    ObsRuns (false : Bool) oneAtom (loop .k1 .k2) (Morphism.CaseIter.embed nest12) (.base ()) :=
  obsRuns_of_abortEquiv loopD (Morphism.CaseIter.derivation nest12D) (.equiv cert)

theorem loop_not_obsRuns_nest21 :
    ¬ ObsRuns (false : Bool) oneAtom (loop .k1 .k2) (Morphism.CaseIter.embed nest21) (.base ()) := fun h =>
  order_separates_native ((LetCase.Structural.Finite.Stop.PureAtom.unfold_validAt_iff effect_pureInhabited loopD
    (Morphism.CaseIter.derivation nest21D) nest12D nest21D cert (.refl (Morphism.CaseIter.derivation nest21D).toHasType)).mp
    ((abortEquiv_iff_repairedLocallySmallValidity false _ _).mp
      ((abortEquiv_iff_obsRuns_of_unfold effect_pureInhabited loopD (Morphism.CaseIter.derivation nest21D)
        nest12D nest21D cert (.refl (Morphism.CaseIter.derivation nest21D).toHasType)).mpr h)))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ReflectExample
