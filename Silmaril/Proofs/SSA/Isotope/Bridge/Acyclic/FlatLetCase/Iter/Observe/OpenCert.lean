module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms

/-! # Proofs: certified open graphs -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {c exits : Nat} {β : BoundCtx (Ty α) c}
  {D : Fin exits → Ty α}

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

namespace OCertGraph

omit [HasEff Φ ε] in
theorem pending_spec (O : OCertGraph α Φ β D) (hβ : ∀ i, IsEnum (β.get i)) (ρ : BoundEnv (CVal α Φ) β) :
    (O.spec hβ ρ).pending = O.pending := by
  exact Finset.sum_congr rfl fun j _ => ORowChain.spec_mids_length' _ (O.chain j)

theorem spec_normalize (O : OCertGraph α Φ β D) (hβ : ∀ i, IsEnum (β.get i)) (ρ : BoundEnv (CVal α Φ) β) :
    ∃ C' : CertGraph α Φ D, C'.pending = 0 ∧ (∀ j, oneRequestBlock (C'.g.block j) = true) ∧
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
        (ITm.bsubst (fun i => Morphism.CaseIter.embed (valσ β ρ i)) (graphTm O.g O.R)) (graphTm C'.g C'.R) PB := by
  rw [graphTm_bsubst']
  exact CertGraph.normalize' (O.spec hβ ρ)

end OCertGraph

variable [DecidableEq α]

theorem ocertified_regionValidity_iff_obs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f) (hβ : ∀ i, IsEnum (β.get i))
    (O O' : OCertGraph α Φ β D)
    (hg : Region.HasType β.toList O.g.erase (List.ofFn D)) (hg' : Region.HasType β.toList O'.g.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) O.g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) O'.g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) := by
  constructor
  · intro h ch htot ρ
    exact O.w.region_obs_eq_of_regionValidity htot O'.w hg hg' h ρ
  · intro h
    refine O.w.regionValidity_of_valuations O'.w hg hg' hβ fun ρ => ?_
    have hgs : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (O.spec hβ ρ).g.erase (List.ofFn D) :=
      FiniteCFG.HasType.erase (O.spec hβ ρ).w.typed
    have hgs' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (O'.spec hβ ρ).g.erase (List.ofFn D) :=
      FiniteCFG.HasType.erase (O'.spec hβ ρ).w.typed
    have closed : RepairedRegionValidity pe hgs hgs' :=
      (certified_regionValidity_iff_obs hvis (O.spec hβ ρ) (O'.spec hβ ρ) hgs hgs').mpr fun ch htot => by
        exact (obs_specialize' htot O.w hβ ρ).trans ((h ch htot ρ).trans (obs_specialize' htot O'.w hβ ρ).symm)
    have hae := ((O.spec hβ ρ).w.regionValidity_iff_iterAbortEquiv pe (O'.spec hβ ρ).w hgs hgs').mp closed
    show LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm O.g O.R))
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm O'.g O'.R)) PB
    rw [graphTm_bsubst', graphTm_bsubst']
    exact hae

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
