module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Pipeline.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Thms

/-! # Proofs: classification, pruning and the observational converse -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

section Rows

variable {n exits : Nat} {g : FiniteCFG Φ n exits 0} {R : Fin n → Ty α} {D : Fin exits → Ty α}
  {silent : Fin n → Bool} {spin : Fin n}

/-- **Classified, then pruned, is a LetIter derivation.** -/
theorem pruned_equiv (w : Witness g BoundCtx.nil R D) (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.pruned silent spin hF hspin) fun k => R (keptEmb (retained g silent spin) k))
      (packedExitType (List.ofFn D)) :=
  (classified_equiv_any' w hF hspin).trans (prune_equiv' (w.classifiedAny hF spin hspin) _ _ _)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **The pruned rows are in #8177's syntactic fragment.** -/
theorem pruned_rows (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true)
    (hvisRows : ∀ j, silent j = false → oneRequestBlock (g.block j) = true) :
    SpinRowsSyn (g.pruned silent spin hF hspin) fun k => silent (keptEmb (retained g silent spin) k) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · exact oneRequestBlock_restrictFlat' _ _ _ (classified_oneRequest' hF spin hk (hvisRows _ hk))
  · have hr := keep_keptEmb (retained g silent spin) k
    have hks : keptEmb _ k = spin ∧ diverges g silent spin = true := by simpa [retained, hk] using hr
    have hb : (g.classified silent spin).block (keptEmb _ k) = .br (Fin.castAdd exits spin) .unit := by
      rw [hks.1]
      simp [FiniteCFG.classified, FiniteCFG.collapseSelf, hks.2]
    have hsp : retained g silent spin spin = true := by simp [retained, hks.2]
    refine ⟨keptIdx _ spin hsp, .unit, ?_, restrictFlat_local' _ _ hb _ hsp, rfl⟩
    show silent (keptEmb (retained g silent spin) (keptIdx _ spin hsp)) = true
    rw [keptEmb_keptIdx]
    exact diverges_silent' g silent hks.2

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- The pruned entry jumps to the new index of the visible entry row. -/
theorem pruned_entry (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a) (hi : i.val < n)
    (hv : silent ⟨i.val, hi⟩ = false) :
    (g.pruned silent spin hF hspin).entry =
      .br (Fin.castAdd exits (keptIdx (retained g silent spin) ⟨i.val, hi⟩ (by simp [retained, hv]))) a := by
  refine restrictFlat_local' _ _ ?_ _ _
  rw [classified_entry_visible' hF hentry hi hv]
  congr 1

end Rows

theorem mrun_castLD_pure {m : Nat} {β : BoundCtx (Ty α) m} {t : LetCase.LocallyNameless.Tm Empty Φ m} {A B : Ty α}
    (e : A = B) (d : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β t A)
    {ρ : BoundEnv (CVal α Φ) β} {v : CVal α Φ A} (h : ∀ ch, mrun (choiceModel pe ch) d ρ = pure v) :
    ∀ ch, mrun (choiceModel pe ch) (castLD e d) ρ = pure (cast (congrArg (CVal α Φ) e) v) := by
  subst e
  exact h

variable {n n' exits : Nat} {g : FiniteCFG Φ n exits 0} {g' : FiniteCFG Φ n' exits 0}
  {R : Fin n → Ty α} {R' : Fin n' → Ty α} {D : Fin exits → Ty α}

/-- **End to end**: classification, pruning and #8177's converse. -/
theorem Witness.regionValidity_iff_obs_classified_proof [DecidableEq α] (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g BoundCtx.nil R D) (w' : Witness g' BoundCtx.nil R' D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {silent : Fin n → Bool} {silent' : Fin n' → Bool} (hF : SilentFwd g R silent) (hF' : SilentFwd g' R' silent')
    {spin : Fin n} {spin' : Fin n'} (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true)
    (hspin' : ∀ c, diverges g' silent' c = true → diverges g' silent' spin' = true)
    (hvisRows : ∀ j, silent j = false → oneRequestBlock (g.block j) = true)
    (hvisRows' : ∀ j, silent' j = false → oneRequestBlock (g'.block j) = true)
    {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry : g.entry = .br i a) (hi : i.val < n)
    (hv : silent ⟨i.val, hi⟩ = false)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil a (R ⟨i.val, hi⟩))
    {v : CVal α Φ (R ⟨i.val, hi⟩)} (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (n' + exits)} {a' : LetCase.LocallyNameless.Tm Empty Φ 0} (hentry' : g'.entry = .br i' a')
    (hi' : i'.val < n') (hv' : silent' ⟨i'.val, hi'⟩ = false)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil a' (R' ⟨i'.val, hi'⟩))
    {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)} (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v') :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) := by
  -- the pruned graphs
  have E := pruned_equiv (pe := pe) w hF hspin
  have E' := pruned_equiv (pe := pe) w' hF' hspin'
  let wP := w.pruned hF spin hspin
  let wP' := w'.pruned hF' spin' hspin'
  have hr : retained g silent spin ⟨i.val, hi⟩ = true := by simp [retained, hv]
  have hr' : retained g' silent' spin' ⟨i'.val, hi'⟩ = true := by simp [retained, hv']
  have hiP : (Fin.castAdd exits (keptIdx _ ⟨i.val, hi⟩ hr)).val < (keptRows (retained g silent spin)).length :=
    (keptIdx _ ⟨i.val, hi⟩ hr).isLt
  have hiP' : (Fin.castAdd exits (keptIdx _ ⟨i'.val, hi'⟩ hr')).val < (keptRows (retained g' silent' spin')).length :=
    (keptIdx _ ⟨i'.val, hi'⟩ hr').isLt
  have eR : R ⟨i.val, hi⟩ = R (keptEmb (retained g silent spin)
      ⟨(Fin.castAdd exits (keptIdx _ ⟨i.val, hi⟩ hr)).val, hiP⟩) := by
    rw [show (⟨(Fin.castAdd exits (keptIdx _ ⟨i.val, hi⟩ hr)).val, hiP⟩ : Fin _) = keptIdx _ ⟨i.val, hi⟩ hr from
      Fin.ext rfl, keptEmb_keptIdx]
  have eR' : R' ⟨i'.val, hi'⟩ = R' (keptEmb (retained g' silent' spin')
      ⟨(Fin.castAdd exits (keptIdx _ ⟨i'.val, hi'⟩ hr')).val, hiP'⟩) := by
    rw [show (⟨(Fin.castAdd exits (keptIdx _ ⟨i'.val, hi'⟩ hr')).val, hiP'⟩ : Fin _) = keptIdx _ ⟨i'.val, hi'⟩ hr' from
      Fin.ext rfl, keptEmb_keptIdx]
  have conv := Witness.regionValidity_iff_obs_spin_syntactic hvis wP wP' (FiniteCFG.HasType.erase wP.typed)
    (FiniteCFG.HasType.erase wP'.typed) (fun k => hR _) (fun k => hR' _)
    (pruned_rows hF hspin hvisRows) (pruned_rows hF' hspin' hvisRows')
    (pruned_entry hF hspin hentry hi hv) hiP (castLD eR da) (mrun_castLD_pure eR da ha)
    (pruned_entry hF' hspin' hentry' hi' hv') hiP' (castLD eR' da') (mrun_castLD_pure eR' da' ha')
  have AE : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.pruned silent spin hF hspin) fun k => R (keptEmb (retained g silent spin) k))
      (packedExitType (List.ofFn D)) := .equiv E
  have AE' : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g' R')
      (graphTm (g'.pruned silent' spin' hF' hspin') fun k => R' (keptEmb (retained g' silent' spin') k))
      (packedExitType (List.ofFn D)) := .equiv E'
  rw [w.regionValidity_iff_iterAbortEquiv pe w' hg hg']
  constructor
  · intro h ch htot
    exact w.region_obs_eq_of_abortEquiv htot w' h env₀
  · intro h
    have hP : ∀ ch, ChoiceTotal pe ch →
        obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
              (g.pruned silent spin hF hspin).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
              (g'.pruned silent' spin' hF' hspin').erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
      fun ch htot => (w.region_obs_eq_of_abortEquiv htot wP AE env₀).symm.trans
        ((h ch htot).trans (w'.region_obs_eq_of_abortEquiv htot wP' AE' env₀))
    exact AE.trans (((wP.regionValidity_iff_iterAbortEquiv pe wP' _ _).mp (conv.mpr hP)).trans AE'.symm)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
