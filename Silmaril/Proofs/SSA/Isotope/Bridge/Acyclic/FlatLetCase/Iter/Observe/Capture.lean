module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Pipeline.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms

/-! # Proofs: the classified converse with read-only enumeration captures -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- **The closed converse for two certificates** (#8186). -/
theorem ClassCert.regionValidity_iff_obs_proof [DecidableEq α] (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (C C' : ClassCert α Φ pe D) :
    RepairedRegionValidity pe (FiniteCFG.HasType.erase C.w.typed) (FiniteCFG.HasType.erase C'.w.typed) ↔
      ∀ ch, ChoiceTotal pe ch →
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.g.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C'.g.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_classified hvis C.w C'.w _ _ C.enum C'.enum C.fwd C'.fwd C.hspin C'.hspin
    C.visible C'.visible C.hentry C.hi C.hv C.da C.ha C'.hentry C'.hi C'.hv C'.da C'.ha

variable [DecidableEq α] {blocks blocks' c : Nat} {g : FiniteCFG Φ blocks exits c} {g' : FiniteCFG Φ blocks' exits c}
  {β : BoundCtx (Ty α) c} {R : Fin blocks → Ty α} {R' : Fin blocks' → Ty α}

/-- **The classified converse with read-only enumeration captures.** Each
valuation's specialized graph is derivably equivalent to a closed
classification certificate. -/
theorem Witness.regionValidity_iff_obs_capture_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (C C' : BoundEnv (CVal α Φ) β → ClassCert α Φ pe D)
    (hC : ∀ ρ, LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (graphTm (g.bsubst (valσ β ρ)) R) (graphTm (C ρ).g (C ρ).R) PB)
    (hC' : ∀ ρ, LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (graphTm (g'.bsubst (valσ β ρ)) R') (graphTm (C' ρ).g (C' ρ).R) PB) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) := by
  constructor
  · intro h ch htot ρ
    exact w.region_obs_eq_of_regionValidity htot w' hg hg' h ρ
  · intro h
    refine w.regionValidity_of_valuations w' hg hg' hβ fun ρ => ?_
    let ws := w.bsubst (valDS β hβ ρ)
    let ws' := w'.bsubst (valDS β hβ ρ)
    have A : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
        (graphTm (g.bsubst (valσ β ρ)) R) (graphTm (C ρ).g (C ρ).R) PB := .equiv (hC ρ)
    have A' : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
        (graphTm (g'.bsubst (valσ β ρ)) R') (graphTm (C' ρ).g (C' ρ).R) PB := .equiv (hC' ρ)
    have hobs : ∀ ch, ChoiceTotal pe ch →
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) (C ρ).g.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) (C' ρ).g.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) := fun ch htot =>
      (ws.region_obs_eq_of_abortEquiv htot (C ρ).w A env₀).symm.trans
        ((obs_specialize' htot w hβ ρ).trans ((h ch htot ρ).trans ((obs_specialize' htot w' hβ ρ).symm.trans
          (ws'.region_obs_eq_of_abortEquiv htot (C' ρ).w A' env₀))))
    show LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g R))
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g' R')) PB
    rw [graphTm_bsubst', graphTm_bsubst']
    exact A.trans (((C ρ).w.regionValidity_iff_iterAbortEquiv pe (C' ρ).w _ _).mp
      ((ClassCert.regionValidity_iff_obs_proof hvis (C ρ) (C' ρ)).mpr hobs) |>.trans A'.symm)

/-- **Capture-independent routing.** If the silent rows forward without
reading captures (each is one jump with an operation-free payload in the open
graph), then every specialization is its own certificate. -/
theorem Witness.regionValidity_iff_obs_capture_stable_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {silent : Fin blocks → Bool} {silent' : Fin blocks' → Bool} {spin : Fin blocks} {spin' : Fin blocks'}
    (hunit : ∀ s, silent s = true → R s = .unit) (hunit' : ∀ s, silent' s = true → R' s = .unit)
    (hfwd : ∀ s, silent s = true → ∃ i a, g.block s = .br i a ∧ opFree a = true)
    (hfwd' : ∀ s, silent' s = true → ∃ i a, g'.block s = .br i a ∧ opFree a = true)
    (hspin : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c, diverges (g.bsubst (valσ β ρ)) silent c = true →
      diverges (g.bsubst (valσ β ρ)) silent spin = true)
    (hspin' : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c, diverges (g'.bsubst (valσ β ρ)) silent' c = true →
      diverges (g'.bsubst (valσ β ρ)) silent' spin' = true)
    (hvisR : ∀ j, silent j = false → oneRequestBlock (g.block j) = true)
    (hvisR' : ∀ j, silent' j = false → oneRequestBlock (g'.block j) = true)
    {i : Fin (blocks + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c} (hentry : g.entry = .br i a)
    (hi : i.val < blocks) (hv : silent ⟨i.val, hi⟩ = false) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (R ⟨i.val, hi⟩))
    {i' : Fin (blocks' + exits)} {a' : LetCase.LocallyNameless.Tm Empty Φ c} (hentry' : g'.entry = .br i' a')
    (hi' : i'.val < blocks') (hv' : silent' ⟨i'.val, hi'⟩ = false) (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a' (R' ⟨i'.val, hi'⟩)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) := by
  have cert : ∀ {n : Nat} {G : FiniteCFG Φ n exits c} {RG : Fin n → Ty α} (wG : Witness G β RG D)
      (_ : ∀ j, IsEnum (RG j)) {sil : Fin n → Bool} {sp : Fin n} (_ : ∀ s, sil s = true → RG s = .unit)
      (_ : ∀ s, sil s = true → ∃ i a, G.block s = .br i a ∧ opFree a = true)
      (_ : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c, diverges (G.bsubst (valσ β ρ)) sil c = true →
        diverges (G.bsubst (valσ β ρ)) sil sp = true)
      (_ : ∀ j, sil j = false → oneRequestBlock (G.block j) = true)
      {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c} (_ : G.entry = .br i a)
      (hi : i.val < n) (_ : sil ⟨i.val, hi⟩ = false) (_ : opFree a = true)
      (_ : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (RG ⟨i.val, hi⟩)),
      ∃ C : BoundEnv (CVal α Φ) β → ClassCert α Φ pe D, ∀ ρ,
        LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
          (graphTm (G.bsubst (valσ β ρ)) RG) (graphTm (C ρ).g (C ρ).R) PB := by
    intro n G RG wG hRG sil sp hu hf hs hvr i a he hi hv hfa da
    have hσ : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ j, opFree (valσ (Φ' := Φ) β ρ j) = true := fun ρ j => opFree_valσ β ρ j
    have hval := fun ρ : BoundEnv (CVal α Φ) β =>
      mrun_opFree' (da.bsubst (valDS β hβ ρ)) (opFree_bsubst' (hσ ρ) a hfa) env₀
    refine ⟨fun ρ => {
      rows := n, g := G.bsubst (valσ β ρ), R := RG, w := wG.bsubst (valDS β hβ ρ), silent := sil, spin := sp,
      fwd := ⟨hu, fun s hs' => by
        obtain ⟨i, a, hb, ha⟩ := hf s hs'
        exact ⟨i, a.bsubst (LetCase.LocallyNameless.Tm.upSub (valσ β ρ)),
          by simp [FiniteCFG.bsubst, hb, Flat.bsubst], opFree_bsubst' (opFree_upSub' (hσ ρ)) a ha⟩⟩,
      hspin := hs ρ, enum := hRG,
      visible := fun j hj => oneRequestBlock_bsubst' (opFree_upSub' (hσ ρ)) _ (hvr j hj),
      entryRow := i, entryArg := a.bsubst (valσ β ρ),
      hentry := by simp [FiniteCFG.bsubst, he, Flat.bsubst], hi := hi, hv := hv,
      da := da.bsubst (valDS β hβ ρ), val := (hval ρ).choose,
      ha := fun ch => (hval ρ).choose_spec _ }, fun ρ => ?_⟩
    exact .refl (wG.bsubst (valDS β hβ ρ)).graphD.toHasType
  obtain ⟨C, hC⟩ := cert w hR hunit hfwd hspin hvisR hentry hi hv hfa da
  obtain ⟨C', hC'⟩ := cert w' hR' hunit' hfwd' hspin' hvisR' hentry' hi' hv' hfa' da'
  exact Witness.regionValidity_iff_obs_capture_proof hvis w w' hg hg' hβ C C' hC hC'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
