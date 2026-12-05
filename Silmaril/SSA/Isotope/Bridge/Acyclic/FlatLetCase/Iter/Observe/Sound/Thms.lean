module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms

/-! # Cyclic observational soundness for choice-induced primitives

Repaired validity, or LetIter `AbortEquiv`, of two exact LetIter derivations
(loops included) gives equal typed finite histories (`RawChoice.obs`) of
their raw runs under the primitive `choicePrimitive pe ch` of every total
choice, at the encoding of every typed environment:

- `obs_eq_of_valid`, `obs_eq_of_abortEquiv`: for LetIter terms, by
  `irun_obs` on both sides and `irun_choice_eq_of_valid`.
- `Witness.region_obs_eq_of_valid`, `Witness.region_obs_eq_of_abortEquiv`:
  for two typed cyclic flat graphs, through their compiled loops, about the
  *original* flat runs `Interaction.region` with packed exits
  (`obs_runTm_graphTm`).
- `Witness.region_obs_eq_of_regionValidity`: the same from native validity
  of the original `.cfg` regions themselves (`RepairedRegionValidity`), via
  `Witness.regionValidity_iff_valid`.

Divergence convention (that of `RawChoice.obs`): completed returns and
finite pending prefixes. An infinite visible run is witnessed by its pending
prefixes, and silent divergence contributes nothing.

This is soundness only. Reflection (equal observations implying validity) is
not claimed, and raw primitives other than those of total choices are not
covered.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

variable {α Φ ε : Type} [DecidableEq α] [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ}

section Terms

variable {n : Nat} {β : BoundCtx (Ty α) n} {a b : ITm Empty Φ n} {A : Ty α}

theorem obs_eq_of_valid (htot : ChoiceTotal pe ch)
    {da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A} {db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A}
    (h : RepairedLocallySmallValidity pe da db) (ρ : BoundEnv (CVal α Φ) β) :
    obs A (runTm (choicePrimitive pe ch) (encEnv ρ) a) = obs A (runTm (choicePrimitive pe ch) (encEnv ρ) b) := by
  rw [irun_obs htot da, irun_obs htot db, irun_choice_eq_of_valid htot h ρ]

theorem obs_eq_of_abortEquiv (htot : ChoiceTotal pe ch)
    (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a A) (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b A)
    (h : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β a b A)
    (ρ : BoundEnv (CVal α Φ) β) :
    obs A (runTm (choicePrimitive pe ch) (encEnv ρ) a) = obs A (runTm (choicePrimitive pe ch) (encEnv ρ) b) := by
  rw [irun_obs htot da, irun_obs htot db, irun_choice_eq_of_abortEquiv htot da db h ρ]

end Terms

section Graphs

variable {blocks blocks' exits c : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α} {R' : Fin blocks' → Ty α} {D : Fin exits → Ty α}

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- **Original flat runs.** Valid compiled loops have original flat runs with
equal typed finite histories. -/
theorem Witness.region_obs_eq_of_valid (htot : ChoiceTotal pe ch) (w : Witness g β R D)
    (w' : Witness g' β R' D) (h : RepairedLocallySmallValidity pe w.graphD w'.graphD)
    (ρ : BoundEnv (CVal α Φ) β) :
    obs (packedExitType (List.ofFn D)) ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
      obs (packedExitType (List.ofFn D)) ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) := by
  rw [← obs_runTm_graphTm, ← obs_runTm_graphTm]
  exact obs_eq_of_valid htot h ρ

theorem Witness.region_obs_eq_of_abortEquiv (htot : ChoiceTotal pe ch) (w : Witness g β R D)
    (w' : Witness g' β R' D)
    (h : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β (graphTm g R) (graphTm g' R')
      (packedExitType (List.ofFn D)))
    (ρ : BoundEnv (CVal α Φ) β) :
    obs (packedExitType (List.ofFn D)) ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
      obs (packedExitType (List.ofFn D)) ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) := by
  rw [← obs_runTm_graphTm, ← obs_runTm_graphTm]
  exact obs_eq_of_abortEquiv htot w.graphD w'.graphD h ρ

/-- **Native region validity.** Original typed flat graphs whose `.cfg`
regions are valid in the repaired class have original flat runs with equal
typed finite histories. -/
theorem Witness.region_obs_eq_of_regionValidity (htot : ChoiceTotal pe ch) (w : Witness g β R D)
    (w' : Witness g' β R' D) (hg : Region.HasType β.toList g.erase (List.ofFn D))
    (hg' : Region.HasType β.toList g'.erase (List.ofFn D)) (h : RepairedRegionValidity pe hg hg')
    (ρ : BoundEnv (CVal α Φ) β) :
    obs (packedExitType (List.ofFn D)) ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
      obs (packedExitType (List.ofFn D)) ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) :=
  w.region_obs_eq_of_valid htot w' ((w.regionValidity_iff_valid pe w' hg hg').mp h) ρ

end Graphs

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
