module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Rows
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Converse

/-! # Proofs: splitting an inlined row at any position -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {D : Fin exits → Ty α}
  {R : Fin (n + 1) → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

omit [HasEff Φ ε] in
theorem front_row {g : FiniteCFG Φ (n + 1) exits 0} (j : Fin (n + 1)) (c : RowChain Φ R D (R j))
    (hrow : g.block j = c.code) : (g.permute (Equiv.swap 0 j)).block 0 = (c.front j).code := by
  simp only [FiniteCFG.permute, RowChain.front, RowChain.code_cast, RowChain.code_relabel, Equiv.swap_apply_left,
    hrow]

omit [HasEff Φ ε] in
theorem front_tail {g : FiniteCFG Φ (n + 1) exits 0} (j : Fin (n + 1))
    (hblk : ∀ k, k ≠ j → oneRequestBlock (g.block k) = true) (k : Fin n) :
    oneRequestBlock ((g.permute (Equiv.swap 0 j)).block k.succ) = true := by
  simp only [FiniteCFG.permute, oneRequestBlock_relabel]
  refine hblk _ fun h => Fin.succ_ne_zero k ?_
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
  exact h

omit [HasEff Φ ε] in
theorem permute_entry {g : FiniteCFG Φ n exits 0} (π : Equiv.Perm (Fin n)) {i : Fin (n + exits)} {a : LTm 0}
    (hentry : g.entry = .br i a) (hi : i.val < n) :
    (g.permute π).entry = .br (Fin.castAdd exits (π.symm ⟨i.val, hi⟩)) a := by
  simp [FiniteCFG.permute, hentry, Flat.relabel, relabelLabel, hi]

/-- **An inlined row at any position is its phase-split normal form, natively**:
transpose it to row `0` (`permute_equiv`), then split (#8050). -/
theorem rowGraph_equiv_split_at {g : FiniteCFG Φ (n + 1) exits 0} (w : Witness g BoundCtx.nil R D)
    (j : Fin (n + 1)) (c : RowChain Φ R D (R j)) (hrow : g.block j = c.code)
    {i : Fin ((n + 1) + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < n + 1)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) :
    LetIter.LocallyNameless.Equiv pe Γ₀ BoundCtx.nil (graphTm g R)
      (.iter (Morphism.CaseIter.embed (rowEntry (c.front j).mids.length
          (injL ((Equiv.swap 0 j).symm ⟨i.val, hi⟩).val a)))
        (Morphism.CaseIter.embed (PChain.splitTm (postL (tailL (g.permute (Equiv.swap 0 j)) fun k => R (Equiv.swap 0 j k)))
          (c.front j).pchain (postL (flatL (c.front j).lastSeg))))) PB := by
  have P := permute_equiv (pe := pe) (Equiv.swap 0 j) w hentry hi da
  have S := rowGraph_equiv_split (pe := pe) (w.permute (Equiv.swap 0 j)) (c.front j) (front_row j c hrow)
    (permute_entry _ hentry hi) ((Equiv.swap 0 j).symm ⟨i.val, hi⟩).isLt (castLD (by simp) da)
  exact P.trans S

variable [DecidableEq α] {n' : Nat} {R' : Fin (n' + 1) → Ty α}

/-- **Observational converse with one inlined row at any position.** -/
theorem rowGraph_regionValidity_iff_obs_at_proof (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB))
    {g : FiniteCFG Φ (n + 1) exits 0} (w : Witness g BoundCtx.nil R D) (j : Fin (n + 1)) (c : RowChain Φ R D (R j))
    (hrow : g.block j = c.code) (hone : c.OneRequest) (hE : c.Enum)
    (hblk : ∀ k, k ≠ j → oneRequestBlock (g.block k) = true) (hR : ∀ k, IsEnum (R k))
    {i : Fin ((n + 1) + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < n + 1)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {g' : FiniteCFG Φ (n' + 1) exits 0} (w' : Witness g' BoundCtx.nil R' D) (j' : Fin (n' + 1))
    (c' : RowChain Φ R' D (R' j')) (hrow' : g'.block j' = c'.code) (hone' : c'.OneRequest) (hE' : c'.Enum)
    (hblk' : ∀ k, k ≠ j' → oneRequestBlock (g'.block k) = true) (hR' : ∀ k, IsEnum (R' k))
    {i' : Fin ((n' + 1) + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < n' + 1)
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  have P := permute_equiv (pe := pe) (Equiv.swap 0 j) w hentry hi da
  have P' := permute_equiv (pe := pe) (Equiv.swap 0 j') w' hentry' hi' da'
  obtain ⟨u, hu⟩ := mrun_castLD (pe := pe)
    (show R ⟨i.val, hi⟩ = (fun k => R (Equiv.swap 0 j k)) ⟨(Fin.castAdd exits ((Equiv.swap 0 j).symm ⟨i.val, hi⟩)).val,
      ((Equiv.swap 0 j).symm ⟨i.val, hi⟩).isLt⟩ by simp) da ⟨v, ha⟩
  obtain ⟨u', hu'⟩ := mrun_castLD (pe := pe)
    (show R' ⟨i'.val, hi'⟩ = (fun k => R' (Equiv.swap 0 j' k))
      ⟨(Fin.castAdd exits ((Equiv.swap 0 j').symm ⟨i'.val, hi'⟩)).val, ((Equiv.swap 0 j').symm ⟨i'.val, hi'⟩).isLt⟩
      by simp) da' ⟨v', ha'⟩
  have key := rowGraph_regionValidity_iff_obs_proof hvis hD (w.permute (Equiv.swap 0 j)) (c.front j)
    (front_row j c hrow) (RowChain.oneRequest_cast _ _ (RowChain.oneRequest_relabel _ c hone))
    (RowChain.enum_cast _ _ (RowChain.enum_relabel _ c hE)) (front_tail j hblk) (fun k => hR _)
    (permute_entry _ hentry hi) ((Equiv.swap 0 j).symm ⟨i.val, hi⟩).isLt _ hu
    (w'.permute (Equiv.swap 0 j')) (c'.front j') (front_row j' c' hrow')
    (RowChain.oneRequest_cast _ _ (RowChain.oneRequest_relabel _ c' hone'))
    (RowChain.enum_cast _ _ (RowChain.enum_relabel _ c' hE')) (front_tail j' hblk') (fun k => hR' _)
    (permute_entry _ hentry' hi') ((Equiv.swap 0 j').symm ⟨i'.val, hi'⟩).isLt _ hu'
    (FiniteCFG.HasType.erase (w.permute (Equiv.swap 0 j)).typed)
    (FiniteCFG.HasType.erase (w'.permute (Equiv.swap 0 j')).typed)
  rw [(w.permute (Equiv.swap 0 j)).regionValidity_iff_iterAbortEquiv pe (w'.permute (Equiv.swap 0 j')) _ _] at key
  rw [w.regionValidity_iff_iterAbortEquiv pe w' hg hg']
  constructor
  · intro h ch htot
    exact w.region_obs_eq_of_abortEquiv htot w' h env₀
  · intro h
    have hπ := key.mpr fun ch htot =>
      ((w.region_obs_eq_of_abortEquiv htot (w.permute (Equiv.swap 0 j)) (.equiv P) env₀).symm.trans
        ((h ch htot).trans (w'.region_obs_eq_of_abortEquiv htot (w'.permute (Equiv.swap 0 j')) (.equiv P') env₀)))
    have A₁ : LetIter.LocallyNameless.AbortEquiv pe Γ₀ BoundCtx.nil (graphTm g R)
        (graphTm (g.permute (Equiv.swap 0 j)) fun k => R (Equiv.swap 0 j k)) PB := .equiv P
    exact A₁.trans (hπ.trans (.equiv P'.symm))

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
