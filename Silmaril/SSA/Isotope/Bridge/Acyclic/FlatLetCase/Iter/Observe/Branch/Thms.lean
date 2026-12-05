module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Branch.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Branch

/-! # Capture-branch silent rows: certificates from the open graph

#8195's capture converse needs, for each valuation, a closed classification
certificate and a derivation to it. Here both are constructed from checks on
the open graph:
- `branchSpec_bsubst'`: every silent row is open capture-branch code
  (`fwdTree 0`). Every capture has a sum type. Specialization therefore
  makes each scrutinee a constructor, giving closed branch code.
- `pick_norm'`: closed branch code is derivably its selected unit jump
  (`Flat.pick`), by `caseBeta` and `letBeta`. `pick_type'` shows the
  selected destination has a `unit` parameter.
- `cert_of_branch'`: the specialized graph with its silent rows normalized
  (`FiniteCFG.branchNorm`) is a `ClassCert`, and the specialized graph is
  derivably equivalent to it. The typing witness, forwarding form,
  one-request visible rows, entry value and enumeration rows come from the
  open graph. Only the spin choice is stated per valuation: it is a decidable
  property of the normalized table.
- `region_obs_branchNorm'`: the observations at a valuation are those of
  the normalized table.
- `Witness.regionValidity_iff_obs_branch`: the open converse. Native
  region validity holds iff, for every total choice and every capture
  valuation, the flat runs have equal typed weak observations.

Effects, request operands, payloads and the ordered exit list are unchanged.
The normalization is a LetIter derivation, with no observation premise.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LetIter.LocallyNameless (Equiv)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Syntax

variable {Φ : Type}

/-- Specialization turns open capture branches into closed branch code. -/
theorem branchSpec_bsubst' {L m k : Nat} (d : Nat) (f : Flat Φ L m) (τ : Fin m → LetCase.LocallyNameless.Tm Empty Φ k)
    (h : fwdTree d f = true) (hτ : ∀ j : Fin m, d < j.val → isSide (τ j) = true) : branchSpec (f.bsubst τ) = true :=
  branchSpec_bsubst d f τ h hτ

theorem pick_some' {L m : Nat} (f : Flat Φ L m) (h : branchSpec f = true) : ∃ i, f.pick = some i :=
  pick_some f h

end Syntax

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {R : Fin n → Ty α}
  {D : Fin exits → Ty α}

local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

omit [HasEff Φ ε] in
/-- The selected destination takes a `unit` payload. -/
theorem pick_type' {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m} (w : Body Φ (append R D) γ f)
    (h : branchSpec f = true) (i : Fin (n + exits)) (hp : f.pick = some i) : append R D i = .unit :=
  pick_type w h i hp

/-- **Closed branch code is derivably its selected unit jump.** -/
theorem pick_norm' {m : Nat} {γ : BoundCtx (Ty α) m} {f : Flat Φ (n + exits) m} (w : Body Φ (append R D) γ f)
    (h : branchSpec f = true) (i : Fin (n + exits)) (hp : f.pick = some i) (hu : append R D i = .unit) :
    Equiv pe (Ctx.nil : Ctx Empty (Ty α)) γ (flatTm f) (flatTm (.br i .unit : Flat Φ (n + exits) m)) (flatTy R D) :=
  pick_norm w h i hp hu

variable {c : Nat} {β : BoundCtx (Ty α) c}

/-- **Per-valuation certificates from capture-branch rows.** -/
theorem cert_of_branch' (hβ : ∀ i, IsEnum (β.get i)) (hβc : ∀ i, ∃ A B, β.get i = .coprod A B)
    {G : FiniteCFG Φ n exits c} (wG : Witness G β R D) (hRG : ∀ j, IsEnum (R j))
    {sil : Fin n → Bool} {sp : Fin n} (hu : ∀ s, sil s = true → R s = .unit)
    (hf : ∀ s, sil s = true → fwdTree 0 (G.block s) = true)
    (hs : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c', diverges ((G.bsubst (valσ β ρ)).branchNorm sil) sil c' = true →
      diverges ((G.bsubst (valσ β ρ)).branchNorm sil) sil sp = true)
    (hvr : ∀ j, sil j = false → oneRequestBlock (G.block j) = true)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c} (he : G.entry = .br i a)
    (hi : i.val < n) (hv : sil ⟨i.val, hi⟩ = false) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (R ⟨i.val, hi⟩)) :
    ∃ C : BoundEnv (CVal α Φ) β → ClassCert α Φ pe D, ∀ ρ,
      Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm (G.bsubst (valσ β ρ)) R) (graphTm (C ρ).g (C ρ).R) PB :=
  cert_of_branch hβ hβc wG hRG hu hf hs hvr he hi hv hfa da

/-- **The specialized graph is derivably its branch normalization.** -/
theorem branchNorm_equiv' (hβ : ∀ i, IsEnum (β.get i)) (hβc : ∀ i, ∃ A B, β.get i = .coprod A B)
    {G : FiniteCFG Φ n exits c} (wG : Witness G β R D)
    {sil : Fin n → Bool} (hf : ∀ s, sil s = true → fwdTree 0 (G.block s) = true) (ρ : BoundEnv (CVal α Φ) β) :
    ∃ _ : Witness ((G.bsubst (valσ β ρ)).branchNorm sil) BoundCtx.nil R D,
      Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm (G.bsubst (valσ β ρ)) R)
        (graphTm ((G.bsubst (valσ β ρ)).branchNorm sil) R) PB :=
  branchNorm_equiv hβ hβc wG hf ρ

/-- **Observations at a valuation are those of the normalized table.** -/
theorem region_obs_branchNorm' [DecidableEq α] (hβ : ∀ i, IsEnum (β.get i))
    (hβc : ∀ i, ∃ A B, β.get i = .coprod A B) {G : FiniteCFG Φ n exits c}
    (wG : Witness G β R D) {sil : Fin n → Bool} (hf : ∀ s, sil s = true → fwdTree 0 (G.block s) = true)
    {ch : Choice α Φ} (htot : ChoiceTotal pe ch) (ρ : BoundEnv (CVal α Φ) β) :
    obs PB ((region (choicePrimitive pe ch) (encEnv ρ) G.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
        ((G.bsubst (valσ β ρ)).branchNorm sil).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  region_obs_branchNorm hβ hβc wG hf htot ρ

variable [DecidableEq α] {blocks' : Nat} {g : FiniteCFG Φ n exits c} {g' : FiniteCFG Φ blocks' exits c}
  {R' : Fin blocks' → Ty α}

/-- **The open converse for capture-branch silent rows.** -/
theorem Witness.regionValidity_iff_obs_branch (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hβc : ∀ i, ∃ A B, β.get i = .coprod A B)
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {silent : Fin n → Bool} {silent' : Fin blocks' → Bool} {spin : Fin n} {spin' : Fin blocks'}
    (hunit : ∀ s, silent s = true → R s = .unit) (hunit' : ∀ s, silent' s = true → R' s = .unit)
    (hfwd : ∀ s, silent s = true → fwdTree 0 (g.block s) = true)
    (hfwd' : ∀ s, silent' s = true → fwdTree 0 (g'.block s) = true)
    (hspin : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c', diverges ((g.bsubst (valσ β ρ)).branchNorm silent) silent c' = true →
      diverges ((g.bsubst (valσ β ρ)).branchNorm silent) silent spin = true)
    (hspin' : ∀ ρ : BoundEnv (CVal α Φ) β, ∀ c', diverges ((g'.bsubst (valσ β ρ)).branchNorm silent') silent' c' = true →
      diverges ((g'.bsubst (valσ β ρ)).branchNorm silent') silent' spin' = true)
    (hvisR : ∀ j, silent j = false → oneRequestBlock (g.block j) = true)
    (hvisR' : ∀ j, silent' j = false → oneRequestBlock (g'.block j) = true)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c} (hentry : g.entry = .br i a)
    (hi : i.val < n) (hv : silent ⟨i.val, hi⟩ = false) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (R ⟨i.val, hi⟩))
    {i' : Fin (blocks' + exits)} {a' : LetCase.LocallyNameless.Tm Empty Φ c} (hentry' : g'.entry = .br i' a')
    (hi' : i'.val < blocks') (hv' : silent' ⟨i'.val, hi'⟩ = false) (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a' (R' ⟨i'.val, hi'⟩)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_branch_proof hvis w w' hg hg' hβ hβc hR hR' hunit hunit' hfwd hfwd' hspin hspin'
    hvisR hvisR' hentry hi hv hfa da hentry' hi' hv' hfa' da'

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
