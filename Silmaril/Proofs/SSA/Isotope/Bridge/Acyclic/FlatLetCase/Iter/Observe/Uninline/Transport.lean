module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Step
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Survive
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms

/-! # Proofs: moving validity and observations along a derivable equivalence -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}
  {b b₁ b' : Nat} {R : Fin b → Ty α} {R₁ : Fin b₁ → Ty α} {R' : Fin b' → Ty α}
  {g : FiniteCFG Φ b exits 0} {g₁ : FiniteCFG Φ b₁ exits 0} {g' : FiniteCFG Φ b' exits 0}

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- **Validity moves along a derivable equivalence of compiled graphs.** -/
theorem validity_congr (w : Witness g BoundCtx.nil R D) (w₁ : Witness g₁ BoundCtx.nil R₁ D)
    (w' : Witness g' BoundCtx.nil R' D)
    (E : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R) (graphTm g₁ R₁) PB)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg₁ : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g₁.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ RepairedRegionValidity pe hg₁ hg' := by
  rw [w.regionValidity_iff_iterAbortEquiv pe w' hg hg', w₁.regionValidity_iff_iterAbortEquiv pe w' hg₁ hg']
  have A : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm g₁ R₁) PB := .equiv E
  have A' : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g₁ R₁)
      (graphTm g R) PB := .equiv E.symm
  exact ⟨fun h => A'.trans h, fun h => A.trans h⟩

variable [DecidableEq α]

/-- **Observations move along a derivable equivalence** (soundness). -/
theorem obs_congr (w : Witness g BoundCtx.nil R D) (w₁ : Witness g₁ BoundCtx.nil R₁ D)
    (E : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R) (graphTm g₁ R₁) PB)
    {ch : Choice α Φ} (htot : ChoiceTotal pe ch) :
    obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase
        >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g₁.erase
        >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  w.region_obs_eq_of_abortEquiv htot w₁ (.equiv E) env₀

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
