module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms

/-! # Proofs: the observational converse for certified multi-row graphs -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}
  [DecidableEq α]

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

omit [DecidableEq α] in
theorem CertGraph.entry_run (C : CertGraph α Φ D) :
    ∃ v : CVal α Φ (C.R C.entryRow), ∀ ch, mrun (choiceModel pe ch) C.da env₀ = pure v := by
  obtain ⟨v, hv⟩ := mrun_opFree' C.da C.hfa env₀
  exact ⟨v, fun _ => hv _⟩

/-- **Observational converse for certified multi-row graphs.** -/
theorem certified_regionValidity_iff_obs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f) (C C' : CertGraph α Φ D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList C.g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList C'.g.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C'.g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  obtain ⟨N, hN, E⟩ := CertGraph.normalize (pe := pe) _ C rfl
  obtain ⟨N', hN', E'⟩ := CertGraph.normalize (pe := pe) _ C' rfl
  obtain ⟨v, hv⟩ := N.entry_run (pe := pe)
  obtain ⟨v', hv'⟩ := N'.entry_run (pe := pe)
  have key := Witness.regionValidity_iff_obs_syntactic hvis N.w N'.w (FiniteCFG.HasType.erase N.w.typed)
    (FiniteCFG.HasType.erase N'.w.typed) N.rowEnum N'.rowEnum N.hentry (Fin.isLt N.entryRow) N.da hv
    N'.hentry (Fin.isLt N'.entryRow) N'.da hv' (N.oneRequest_of_pending_zero hN) (N'.oneRequest_of_pending_zero hN')
  rw [N.w.regionValidity_iff_iterAbortEquiv pe N'.w _ _] at key
  rw [C.w.regionValidity_iff_iterAbortEquiv pe C'.w hg hg']
  constructor
  · intro h ch htot
    exact C.w.region_obs_eq_of_abortEquiv htot C'.w h env₀
  · intro h
    have hN := key.mpr fun ch htot =>
      (obs_congr C.w N.w E htot).symm.trans ((h ch htot).trans (obs_congr C'.w N'.w E' htot))
    have A : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm C.g C.R)
        (graphTm N.g N.R) PB := .equiv E
    exact A.trans (hN.trans (.equiv E'.symm))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
