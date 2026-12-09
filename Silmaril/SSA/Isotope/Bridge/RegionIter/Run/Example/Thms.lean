module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Run.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Run.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Certified.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Run.Example

/-! # Regression: a nested effectful region with a cross-level back edge

- `region_effNested`: for every raw primitive and environment, the native run
  of `effNested f` equals that of `effDirect f`: one call to `f`, then exit `0`
  with the reply. The proof computes the two nested `iterate` loops.
- `region_effNested_request`: under the free primitive `request`, that run is
  the single visible call `f ()` followed by exit `0` with the reply.
- `nested_obs`: the certified nested cyclic region of #7745 (`nested`) and
  the direct exit have equal typed observations, via
  `region_obs_eq_of_regionValidity`.
- `runTm_encode_effNested`: through `runTm_encodeRegion`, the compiled
  programs (two nested LetIter loops, against no loop) have equal raw
  interaction trees under every primitive.
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.RunExample

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region request Event)
open LambdaSSA.Acyclic.FlatLetCase (runTm)

variable {F : Type → Type} {Φ α : Type}

theorem effNested_scoped (f : Φ) : (effNested f).Scoped 1 0 := by
  simp [effNested, effInner, LambdaSSA.Region.Scoped, LambdaSSA.Tm.Scoped]

theorem effDirect_scoped (f : Φ) : (effDirect f).Scoped 1 0 := by
  simp [effDirect, LambdaSSA.Region.Scoped, LambdaSSA.Tm.Scoped]

theorem region_effNested (instr : Primitive F Φ α) (f : Φ) (env : Env α) :
    region instr env (effNested f) = region instr env (effDirect f) :=
  region_effNested_proof instr f env

theorem region_effNested_request (f : Φ) (env : Env α) :
    region request env (effNested f) =
      Silmaril.Elgot.ITree.vis (Event.call f .unit) (fun y => pure (0, y)) := by
  rw [region_effNested]
  simp only [effDirect, region, LambdaSSA.Semantics.Interaction.term, request, pure_bind,
    Silmaril.Elgot.ITree.vis_bind]
  rfl

theorem runTm_encode_effNested (instr : Primitive F Φ α) (f : Φ) (env : Env α) :
    runTm instr env (encodeRegion (effNested f) (effNested_scoped f)) =
      runTm instr env (encodeRegion (effDirect f) (effDirect_scoped f)) := by
  rw [runTm_encodeRegion, runTm_encodeRegion, region_effNested]

section Typed

open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open Example (nested direct exitT nested_scoped direct_scoped nested_regionValidity)

variable {α Φ ε : Type} [DecidableEq α] [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ}

/-- The certified nested cyclic region of #7745 and the direct exit have
native runs with equal typed finite histories, through native validity. -/
theorem nested_obs (htot : ChoiceTotal pe ch) (ρ : BoundEnv (CVal α Φ) (.nil : BoundCtx (Ty α) 0)) :
    obs (SSA.FiniteSum.sumTy (exitT α)) ((region (choicePrimitive pe ch) (encEnv ρ) (nested Φ) >>= fun out =>
        pure (LambdaSSA.Region.packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Silmaril.Isotope.Value (RAtom α Φ)))) =
      obs (SSA.FiniteSum.sumTy (exitT α)) ((region (choicePrimitive pe ch) (encEnv ρ) (direct Φ) >>= fun out =>
        pure (LambdaSSA.Region.packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Silmaril.Isotope.Value (RAtom α Φ)))) :=
  region_obs_eq_of_regionValidity htot nested_scoped direct_scoped _ _ (nested_regionValidity pe) ρ

end Typed

end Silmaril.Isotope.Morphism.SSAIter.RunExample
