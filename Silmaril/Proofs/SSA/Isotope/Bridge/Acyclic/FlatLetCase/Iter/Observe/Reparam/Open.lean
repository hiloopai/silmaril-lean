module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Syntax
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Prefix
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms

/-! # Proofs: the open converse after reparameterization -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)
open LetIter.LocallyNameless.Regroup (pl pl_hasType bsubst_pl)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetCase.LocallyNameless (Derivation DerivSubst)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

variable {n exits : Nat} {D : Fin exits → Ty α} {R R₂ : Fin n → Ty α}

local notation "PB" => packedExitType (List.ofFn D)

/-- The reparameterized graph whose entry jump carries the encoded argument. -/
def reparamGraph (g : FiniteCFG Φ n exits 0) (enc dec : Fin n → LTm 1) (i : Fin (n + exits)) (hi : i.val < n)
    (a : LTm 0) : FiniteCFG Φ n exits 0 :=
  ⟨.br i ((enc ⟨i.val, hi⟩).bsubst fun _ => a), (g.reparam enc dec).block⟩

/-- A closed argument, typed. -/
def argDS {A : Ty α} {a : LTm 0} (da : LDer BoundCtx.nil a A) :
    DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) BoundCtx.nil
      (fun _ => a) :=
  fun j => match j with
    | ⟨0, _⟩ => da

/-- Its typing witness. -/
def Witness.reparamG {g : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D) (enc dec : Fin n → LTm 1)
    (encD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
    (decD : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))
    (i : Fin (n + exits)) (hi : i.val < n) {a : LTm 0} (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    Witness (reparamGraph g enc dec i hi a) BoundCtx.nil R₂ D where
  entry := .br i ⟨_, castLD (append_lt i hi).symm ((encD ⟨i.val, hi⟩).bsubst (argDS da))⟩
  block := (w.reparam enc dec encD decD).block

variable (enc dec : Fin n → LetCase.LocallyNameless.Tm Empty Φ 1)
  (encD : ∀ k, LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
    ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k)) (enc k) (R₂ k))
  (decD : ∀ k, LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
    ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂ k)) (dec k) (R k))

include encD decD in
/-- **Encoding the entry argument directly** is derivable. -/
theorem reparamG_equiv {g : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D) {i : Fin (n + exits)}
    {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < n) (hfa : opFree a = true)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    Equiv pe Γ₀ BoundCtx.nil (graphTm (g.reparam enc dec) R₂) (graphTm (reparamGraph g enc dec i hi a) R₂) PB := by
  have hB₂ := fun k => flatTm_hasType' ((w.reparam enc dec encD decD).block k)
  rw [graphTm_loopK, graphTm_loopK]
  refine .case (A := PB) (B := packedExitType (List.ofFn R₂)) ?_
    (.refl (.bv (ι := 0) : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc PB) (.bv 0) PB))
    (.refl (loopK_hasType _ hB₂))
  have hE : (g.reparam enc dec).entry = .let₁ a (.br i (atTop (enc ⟨i.val, hi⟩))) := by
    show g.entry.reparam enc = _
    rw [hentry, reparam_br_lt enc i a hi]
  rw [hE]
  have ha : HasType Φ Γ₀ BoundCtx.nil (Morphism.CaseIter.embed a) (R ⟨i.val, hi⟩) :=
    Morphism.CaseIter.embed_hasType da.toHasType
  have hbody : HasType Φ Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R ⟨i.val, hi⟩))
      (.inr (Positional.Iter.inj i.val (pl (.bv 0) (Morphism.CaseIter.embed (enc ⟨i.val, hi⟩))))) (flatTy R₂ D) :=
    .inr (inj_hasType n R₂ ⟨i.val, hi⟩ (pl_hasType .bv (Morphism.CaseIter.embed_hasType (encD _).toHasType)))
  have e := Equiv.letBeta (pureEff := pe) (pure_embed a hfa) ha hbody
  have h₁ : flatTm (.let₁ a (.br i (atTop (enc ⟨i.val, hi⟩))) : Flat Φ (n + exits) 0) =
      .let₁ (Morphism.CaseIter.embed a)
        (.inr (Positional.Iter.inj i.val (pl (.bv 0) (Morphism.CaseIter.embed (enc ⟨i.val, hi⟩))))) := by
    simp [flatTm, routeTm, hi, embed_atTop]
  have h₂ : ITm.instantiate (.inr (Positional.Iter.inj i.val (pl (.bv 0) (Morphism.CaseIter.embed (enc ⟨i.val, hi⟩)))))
      (Morphism.CaseIter.embed a) = flatTm (reparamGraph g enc dec i hi a).entry := by
    simp only [ITm.instantiate, ITm.bsubst, bsubst_inj, bsubst_pl, reparamGraph, flatTm, routeTm, hi, ↓reduceIte,
      Morphism.CaseIter.embed_bsubst]
    rfl
  rw [h₁]
  rw [h₂] at e
  exact e

section Open

variable [DecidableEq α] {n' c : Nat} {β : BoundCtx (Ty α) c} {R' R₂' : Fin n' → Ty α}
  {g : FiniteCFG Φ n exits c} {g' : FiniteCFG Φ n' exits c}

include encD decD in
/-- **The open converse after reparameterization.** -/
theorem Witness.regionValidity_iff_obs_reparam_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR₂ : ∀ j, IsEnum (R₂ j)) (hR₂' : ∀ j, IsEnum (R₂' j))
    (hret : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R k))
      (Morphism.CaseIter.embed (.let₁ (enc k) (atTop (dec k)))) (.bv 0) (R k))
    (henc : ∀ k, opFree (enc k) = true) (hdec : ∀ k, opFree (dec k) = true)
    (enc' dec' : Fin n' → LTm 1)
    (encD' : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' k)) (enc' k) (R₂' k))
    (decD' : ∀ k, LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R₂' k)) (dec' k) (R' k))
    (hret' : ∀ k, Equiv pe Γ₀ ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (R' k))
      (Morphism.CaseIter.embed (.let₁ (enc' k) (atTop (dec' k)))) (.bv 0) (R' k))
    (henc' : ∀ k, opFree (enc' k) = true) (hdec' : ∀ k, opFree (dec' k) = true)
    (hpre : ∀ j, prefixOneRequest (g.block j) = true) (hpre' : ∀ j, prefixOneRequest (g'.block j) = true)
    {i : Fin (n + exits)} {a : LTm c} (hentry : g.entry = .br i a) (hi : i.val < n) (hfa : opFree a = true)
    (da : LDer β a (R ⟨i.val, hi⟩))
    {i' : Fin (n' + exits)} {a' : LTm c} (hentry' : g'.entry = .br i' a') (hi' : i'.val < n')
    (hfa' : opFree a' = true) (da' : LDer β a' (R' ⟨i'.val, hi'⟩)) :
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
    have hσ := opFree_valσ β ρ
    -- the specialized graphs
    have hGe : (g.bsubst (valσ β ρ)).entry = .br i (a.bsubst (valσ β ρ)) := by
      simp [FiniteCFG.bsubst, hentry, Flat.bsubst]
    have hGe' : (g'.bsubst (valσ β ρ)).entry = .br i' (a'.bsubst (valσ β ρ)) := by
      simp [FiniteCFG.bsubst, hentry', Flat.bsubst]
    have hGpre : ∀ j, prefixOneRequest ((g.bsubst (valσ β ρ)).block j) = true := fun j =>
      prefixOneRequest_bsubst (opFree_upSub' hσ) _ (hpre j)
    have hGpre' : ∀ j, prefixOneRequest ((g'.bsubst (valσ β ρ)).block j) = true := fun j =>
      prefixOneRequest_bsubst (opFree_upSub' hσ) _ (hpre' j)
    have hfaρ := opFree_bsubst' hσ a hfa
    have hfaρ' := opFree_bsubst' hσ a' hfa'
    let ws := w.bsubst (valDS β hβ ρ)
    let ws' := w'.bsubst (valDS β hβ ρ)
    let daρ := da.bsubst (valDS β hβ ρ)
    let daρ' := da'.bsubst (valDS β hβ ρ)
    let C := reparamGraph (g.bsubst (valσ β ρ)) enc dec i hi (a.bsubst (valσ β ρ))
    let C' := reparamGraph (g'.bsubst (valσ β ρ)) enc' dec' i' hi' (a'.bsubst (valσ β ρ))
    let W := ws.reparamG enc dec encD decD i hi daρ
    let W' := ws'.reparamG enc' dec' encD' decD' i' hi' daρ'
    have A : LetIter.LocallyNameless.AbortEquiv pe Γ₀ BoundCtx.nil (graphTm (g.bsubst (valσ β ρ)) R) (graphTm C R₂) PB :=
      .equiv ((reparam_equiv enc dec encD decD hret ws henc).trans
        (reparamG_equiv enc dec encD decD ws hGe hi hfaρ daρ))
    have A' : LetIter.LocallyNameless.AbortEquiv pe Γ₀ BoundCtx.nil (graphTm (g'.bsubst (valσ β ρ)) R') (graphTm C' R₂')
        PB :=
      .equiv ((reparam_equiv enc' dec' encD' decD' hret' ws' henc').trans
        (reparamG_equiv enc' dec' encD' decD' ws' hGe' hi' hfaρ' daρ'))
    -- the closed one-request certificates
    have hbe : opFree ((enc ⟨i.val, hi⟩).bsubst fun _ => a.bsubst (valσ β ρ)) = true :=
      opFree_bsubst' (fun _ => hfaρ) _ (henc _)
    have hbe' : opFree ((enc' ⟨i'.val, hi'⟩).bsubst fun _ => a'.bsubst (valσ β ρ)) = true :=
      opFree_bsubst' (fun _ => hfaρ') _ (henc' _)
    have dE := (encD ⟨i.val, hi⟩).bsubst (argDS daρ)
    have dE' := (encD' ⟨i'.val, hi'⟩).bsubst (argDS daρ')
    obtain ⟨v, hv⟩ := mrun_opFree' dE hbe env₀
    obtain ⟨v', hv'⟩ := mrun_opFree' dE' hbe' env₀
    have hobs : ∀ ch, ChoiceTotal pe ch →
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) C'.erase >>=
            fun out => pure (packedExitValue out.1 out.2) : RT)) := fun ch htot =>
      (ws.region_obs_eq_of_abortEquiv htot W A env₀).symm.trans
        ((obs_specialize' htot w hβ ρ).trans ((h ch htot ρ).trans ((obs_specialize' htot w' hβ ρ).symm.trans
          (ws'.region_obs_eq_of_abortEquiv htot W' A' env₀))))
    show LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g R))
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g' R')) PB
    rw [graphTm_bsubst', graphTm_bsubst']
    have hC : RepairedRegionValidity pe (FiniteCFG.HasType.erase W.typed) (FiniteCFG.HasType.erase W'.typed) :=
      (Witness.regionValidity_iff_obs_oneRequest hvis W W' (FiniteCFG.HasType.erase W.typed)
        (FiniteCFG.HasType.erase W'.typed) hR₂ hR₂' (rfl : C.entry = _) hi dE (fun ch => hv _)
        (rfl : C'.entry = _) hi' dE' (fun ch => hv' _)
        (fun j => W.block_phaseOneStep_prefix hvis j
          (prefixOneRequest_reparam_block _ enc dec henc hdec hGpre j))
        (fun j => W'.block_phaseOneStep_prefix hvis j
          (prefixOneRequest_reparam_block _ enc' dec' henc' hdec' hGpre' j))).mpr hobs
    exact A.trans (((W.regionValidity_iff_iterAbortEquiv pe W' (FiniteCFG.HasType.erase W.typed)
      (FiniteCFG.HasType.erase W'.typed)).mp hC).trans A'.symm)

end Open

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
