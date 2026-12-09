module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Run.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Run.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Run

/-! # The native region compiler runs as the native region

`runTm_encodeRegion`: for every raw interaction primitive `instr` (typed or
not, choice-induced or not), every runtime environment and every scoped
native λSSA region `r` (full syntax, nested CFGs anywhere, cross-level back
edges, no typing), the raw LetIter run of `SSAIter.encodeRegion r` equals the
native interaction run `Interaction.region instr env r` (which uses the actual
weak interaction-tree iterator at every CFG), followed by packing the exit
(`packedExitValue`). The trees are weak interaction trees, so this equality is
weak bisimilarity: it preserves returns, pending calls, infinite visible runs
and silent divergence.

This is a different statement from the older preservation results for the
same compiler in `Raw` (`encodeRegion_eval_iff`, `encodeRegion_diverges_iff`).
Those concern the relational big-step semantics (`Region.Eval`, a
deterministic primitive relation) and its divergence predicate. They are not
used here and do not by themselves give interaction-tree agreement.

Proof:
- `runTm_encodeRegionWith`, by induction on the region, for every emitter
  with run semantics `RunEmit` (`inject_run`, `emitCFG_run`);
- each CFG binder (`runTm_encodeDispatch` in the proofs) uses the uniformity
  argument of #7677 with the packed state map, applied to arbitrary compiled
  block code;
- `region_bind_congr`: a scoped region only returns in-scope labels, so the
  outward re-dispatch of nested exits agrees with the emitter.

**Observation.** `region_obs_eq_of_regionValidity`: over free type codes, two
typed native regions that are valid in the repaired class
(`RepairedRegionValidity`, which by #7745 is LetIter abort equivalence of their
compiled programs) have native runs with equal typed finite histories
(`RawChoice.obs`) under every total choice-induced primitive and every typed
environment. It combines #7708 (`obs_eq_of_valid`), #7745 and
`runTm_encodeRegion`. This is soundness only; reflection is not claimed.
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive region Transfer Event)
open Silmaril.Elgot.ITree (Tree)
open LambdaSSA.Region (packedExitValue)
open LambdaSSA.Acyclic.FlatLetCase (runTm RepairedRegionValidity)
open SSA.FiniteSum (sumTy)
open LetIter.LocallyNameless renaming Tm → ITm

section Run

variable {F : Type → Type} {Φ α : Type} (instr : Primitive F Φ α)

/-- A scoped region only returns in-scope labels. -/
theorem region_bind_congr (r : LambdaSSA.Region Φ) {labels vars : Nat} (hs : r.Scoped labels vars)
    (env : Env α) {B : Type} (f g : Transfer α → Tree F B)
    (h : ∀ out : Transfer α, out.1 < labels → f out = g out) :
    region instr env r >>= f = region instr env r >>= g :=
  RunProofs.region_bind_congr instr r hs env f g h

theorem inject_run {labels : Nat} : RunEmit instr (labels := labels) (fun i a => inject i a) packedExitValue :=
  RunProofs.inject_run instr

theorem emitCFG_run {blocks exits : Nat} :
    RunEmit instr (emitCFG (Φ := Φ) (blocks := blocks) (exits := exits)) (cfgValue blocks) :=
  RunProofs.emitCFG_run instr

/-- **Every scoped native region, for any emitter with run semantics.** -/
theorem runTm_encodeRegionWith (r : LambdaSSA.Region Φ) {labels n : Nat} (hs : r.Scoped labels n)
    {emit : {n : Nat} → Fin labels → ITm Empty Φ n → ITm Empty Φ n}
    {E : Nat → Silmaril.Isotope.Value α → Silmaril.Isotope.Value α} (hemit : RunEmit instr emit E)
    (env : Env α) :
    runTm instr env (encodeRegionWith emit r hs) = region instr env r >>= fun out => pure (E out.1 out.2) :=
  RunProofs.runTm_encodeRegionWith instr r hs hemit env

/-- **The compiled program runs as the original native region.** -/
theorem runTm_encodeRegion (r : LambdaSSA.Region Φ) {labels n : Nat} (hs : r.Scoped labels n) (env : Env α) :
    runTm instr env (encodeRegion r hs) =
      region instr env r >>= fun out => pure (packedExitValue out.1 out.2) :=
  runTm_encodeRegionWith instr r hs (inject_run instr) env

end Run

section Observe

open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [DecidableEq α] [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ}
  {r r' : LambdaSSA.Region Φ} {labels n : Nat} {L : Fin labels → Ty α} {β : BoundCtx (Ty α) n}

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (Silmaril.Isotope.Value (RAtom α Φ))

/-- **Native validity gives equal native observations.** -/
theorem region_obs_eq_of_regionValidity (htot : ChoiceTotal pe ch) (hs : r.Scoped labels n)
    (hs' : r'.Scoped labels n) (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L))
    (hr' : LambdaSSA.Region.HasType β.toList r' (List.ofFn L)) (h : RepairedRegionValidity pe hr hr')
    (ρ : BoundEnv (CVal α Φ) β) :
    obs (sumTy L) ((region (choicePrimitive pe ch) (encEnv ρ) r >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
      obs (sumTy L) ((region (choicePrimitive pe ch) (encEnv ρ) r' >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) :=
  RunProofs.region_obs_eq_of_regionValidity htot hs hs' hr hr' h ρ

end Observe

end Silmaril.Isotope.Morphism.SSAIter
