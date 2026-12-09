module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Thms
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentExit.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.Lifted.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Refine.Extract

/-! # Extracting the observation order from ordered compiled validity

This closes the direction from ordered compiled categorical validity to the
one-way order on actual mutable observations. It holds on the typed
writable-register fragment of #8357 (`SilentExitSource`: visible one-request
rows, ranked silent rows, finite entry and packet inputs), over a fully
visible signature and a label preorder `le` whose related labels share
argument and reply types.

**The separating model.** It reuses the existing pieces and adds no axioms:
- the Kleisli category of the pending-request trace monad `CObs`, the
  monad of the actual choice observations;
- the type model `ofTypeModel (CVal α F)` with the choice model as
  instructions;
- `typingCoherent_ofType`, shared tensors, and the free-code region
  coherence.

Its hom order is the lower lifting of an outcome order (`Ordered.Lifted`):
an outcome is below another when it returns the same value or stops at a
related pending request, and its exchanges are related one by one by
`EventLe`. The ordered laws are `Lifted.liftedLaws`, proved for any
`TraceOrder` like `TraceModel.traceLaws`. A request of a lower label is
below a request of a higher one at the same operand. So the primitive steps
`labelRel le` hold, at every derivation, through typing coherence and
explicit type casts.

**Extraction.**
- `Witness.obsLe_of_orderedRegionValidity'`: ordered compiled validity of
  two typed flat graphs orders the weak observations of their region runs,
  at every valuation. The region inequality transfers to the compiled loops
  through the invertible context comparison and exit decoder, then to the
  direct monadic runs (`denoteOfType_eq`), then to the region observations
  (`irun_obs`, `obs_runTm_graphTm`).
- `SilentExitSource.obsLe_of_orderedRegionValidity'`: the same for mutable
  sources. The weak observations of the actual mutable runs are ordered by
  `ObsLe le`, for every choice, entry packet and matching stores. This
  covers every finite observation: pending stops and exits with their
  payloads.
- `SilentExitSource.not_orderedRegionValidity_of_not_obsLe`: the
  refutation form. One store at which the observation order fails refutes
  ordered compiled validity.

**Not claimed.**
- `ObsLe` does not imply the literal lockstep `RTLRefines`, which rejects
  harmless syntactic changes.
- The converse `ObsLe` ⇒ ordered validity is not proved.
- Source equational saturation, silent cycles, live-out combinations and
  pure primitives are not treated.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (Witness)
open Morphism.SSAIter (OrderedRegionValidity)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive encEnv)
open LambdaSSA.Semantics.Interaction (region Event)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α F ε : Type} [HasTy F (Ty α)] [HasEff F ε] {pe : ε} {le : F → F → Bool} [DecidableEq α]

/-- **Extraction for compiled regions.** -/
theorem Witness.obsLe_of_orderedRegionValidity' (hvis : ∀ f : F, ¬ IsPure pe f) (hrefl : ∀ f, le f f = true)
    (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true) (hsig : LabelSig (α := α) le)
    {blocks blocks' exits c : Nat} {g : LambdaSSA.FiniteCFG F blocks exits c}
    {g' : LambdaSSA.FiniteCFG F blocks' exits c} {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α}
    {R' : Fin blocks' → Ty α} {D : Fin exits → Ty α} (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : LambdaSSA.Region.HasType β.toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList g'.erase (List.ofFn D))
    (h : OrderedRegionValidity pe (labelRel le) hg hg') (ch : Choice α F) (ρ : BoundEnv (CVal α F) β) :
    ObsLe le
      (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out => pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event F (RAtom α F)) (Value (RAtom α F)))))
      (LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out => pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event F (RAtom α F)) (Value (RAtom α F))))) :=
  Witness.obsLe_of_orderedRegionValidity hvis hrefl htrans hsig w w' hg hg' h ch ρ

variable {V K : Type 1} [DecidableEq V] [DecidableEq K] {regs : List (V × Ty α)}

/-- **Extraction for mutable sources.** -/
theorem SilentExitSource.obsLe_of_orderedRegionValidity' (hvis : ∀ f : F, ¬ IsPure pe f)
    (hrefl : ∀ f, le f f = true) (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true)
    (hsig : LabelSig (α := α) le) {source source' : CFG V K F} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    (S : SilentExitSource V K F source regs p rank E) (S' : SilentExitSource V K F source' regs p rank' E')
    {exits : List K} {ptys : K → Ty α} {D : Fin exits.length → Ty α} {ann ann' : V → Option (Ty α)}
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source').blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (accepted' : compile source' exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g'.erase (List.ofFn D))
    (h : OrderedRegionValidity pe (labelRel le) hg hg') (ch : Choice α F)
    (ρ : BoundEnv (CVal α F) (regsβ (entryIns p P regs)))
    (store store' : V → Value (ULift.{1} (RAtom α F)))
    (hs : ∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
      (encEnv ρ i.val).map ULift.up = store ((entryIns p P regs).map Prod.fst)[i])
    (hs' : ∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
      (encEnv ρ i.val).map ULift.up = store' ((entryIns p P regs).map Prod.fst)[i]) :
    ObsLe le (choiceObs pe ch source exits store (packedExitType (List.ofFn D)))
      (choiceObs pe ch source' exits store' (packedExitType (List.ofFn D))) :=
  SilentExitSource.obsLe_of_orderedRegionValidity hvis hrefl htrans hsig S S' P he he' hty hty' accepted accepted'
    hg hg' h ch ρ store store' hs hs'

/-- **Refutation**: a failure of the observation order at one store refutes
ordered compiled validity. -/
theorem SilentExitSource.not_orderedRegionValidity_of_not_obsLe (hvis : ∀ f : F, ¬ IsPure pe f)
    (hrefl : ∀ f, le f f = true) (htrans : ∀ f g h, le f g = true → le g h = true → le f h = true)
    (hsig : LabelSig (α := α) le) {source source' : CFG V K F} {p : V} {rank rank' : K → Nat} {E E' : K → Bool}
    (S : SilentExitSource V K F source regs p rank E) (S' : SilentExitSource V K F source' regs p rank' E')
    {exits : List K} {ptys : K → Ty α} {D : Fin exits.length → Ty α} {ann ann' : V → Option (Ty α)}
    (P : Ty α) (he : ptys S.entryLabel = P) (he' : ptys S'.entryLabel = P)
    (hty : argsTypedD source exits regs ptys D ann = true) (hty' : argsTypedD source' exits regs ptys D ann' = true)
    {g : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source).blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG F (CFG.Cyclic.Versioning.compile source').blocks.length exits.length
      ((entryIns p P regs).map Prod.fst).length}
    (accepted : compile source exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g)
    (accepted' : compile source' exits (fun i => ((entryIns p P regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns p P regs)).toList g'.erase (List.ofFn D))
    (ch : Choice α F) (ρ : BoundEnv (CVal α F) (regsβ (entryIns p P regs)))
    (store : V → Value (ULift.{1} (RAtom α F)))
    (hs : ∀ i : Fin ((entryIns p P regs).map Prod.fst).length,
      (encEnv ρ i.val).map ULift.up = store ((entryIns p P regs).map Prod.fst)[i])
    (hne : ¬ ObsLe le (choiceObs pe ch source exits store (packedExitType (List.ofFn D)))
      (choiceObs pe ch source' exits store (packedExitType (List.ofFn D)))) :
    ¬ OrderedRegionValidity pe (labelRel le) hg hg' := fun h =>
  hne (SilentExitSource.obsLe_of_orderedRegionValidity hvis hrefl htrans hsig S S' P he he' hty hty' accepted
    accepted' hg hg' h ch ρ store store hs hs)

end Silmaril.Isotope.Bridge.NamedFlat
