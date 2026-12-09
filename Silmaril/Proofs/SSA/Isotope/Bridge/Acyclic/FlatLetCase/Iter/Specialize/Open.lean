module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Compile
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Instances.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Thms
public import Silmaril.SSA.Isotope.LetIter.Monadic.Substitution.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient

/-! # Proofs: open graphs with enumeration captures -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

section Syntax

variable {Φ : Type}

theorem opFree_rename {n m : Nat} (ρ : Fin n → Fin m) :
    ∀ t : LetCase.LocallyNameless.Tm Empty Φ n, opFree (t.rename ρ) = opFree t
  | .fv _ => rfl
  | .bv _ => rfl
  | .op _ _ => rfl
  | .let₁ a b => by simp [LetCase.LocallyNameless.Tm.rename, opFree, opFree_rename ρ a, opFree_rename _ b]
  | .unit => rfl
  | .pair a b => by simp [LetCase.LocallyNameless.Tm.rename, opFree, opFree_rename ρ a, opFree_rename ρ b]
  | .let₂ a b => by simp [LetCase.LocallyNameless.Tm.rename, opFree, opFree_rename ρ a, opFree_rename _ b]
  | .inl a => by simp [LetCase.LocallyNameless.Tm.rename, opFree, opFree_rename ρ a]
  | .inr a => by simp [LetCase.LocallyNameless.Tm.rename, opFree, opFree_rename ρ a]
  | .case e l r => by
    simp [LetCase.LocallyNameless.Tm.rename, opFree, opFree_rename ρ e, opFree_rename _ l, opFree_rename _ r]
  | .abort a => by simp [LetCase.LocallyNameless.Tm.rename, opFree, opFree_rename ρ a]

theorem opFree_upSub {n m : Nat} {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m} (hσ : ∀ i, opFree (σ i) = true) :
    ∀ i, opFree (LetCase.LocallyNameless.Tm.upSub σ i) = true := fun i =>
  Fin.cases rfl (fun j => by
    simp only [LetCase.LocallyNameless.Tm.upSub, Fin.cases_succ, LetCase.LocallyNameless.Tm.lift, opFree_rename]
    exact hσ j) i

theorem opFree_bsubst : ∀ {n m : Nat} {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m}, (∀ i, opFree (σ i) = true) →
    ∀ t : LetCase.LocallyNameless.Tm Empty Φ n, opFree t = true → opFree (t.bsubst σ) = true
  | _, _, _, _, .fv _, _ => rfl
  | _, _, _, hσ, .bv i, _ => hσ i
  | _, _, _, _, .op _ _, h => by simp [opFree] at h
  | _, _, _, hσ, .let₁ a b, h => by
    simp only [opFree, Bool.and_eq_true] at h
    simp [LetCase.LocallyNameless.Tm.bsubst, opFree, opFree_bsubst hσ a h.1, opFree_bsubst (opFree_upSub hσ) b h.2]
  | _, _, _, _, .unit, _ => rfl
  | _, _, _, hσ, .pair a b, h => by
    simp only [opFree, Bool.and_eq_true] at h
    simp [LetCase.LocallyNameless.Tm.bsubst, opFree, opFree_bsubst hσ a h.1, opFree_bsubst hσ b h.2]
  | _, _, _, hσ, .let₂ a b, h => by
    simp only [opFree, Bool.and_eq_true] at h
    simp [LetCase.LocallyNameless.Tm.bsubst, opFree, opFree_bsubst hσ a h.1,
      opFree_bsubst (opFree_upSub (opFree_upSub hσ)) b h.2]
  | _, _, _, hσ, .inl a, h => by simp [LetCase.LocallyNameless.Tm.bsubst, opFree, opFree_bsubst hσ a h]
  | _, _, _, hσ, .inr a, h => by simp [LetCase.LocallyNameless.Tm.bsubst, opFree, opFree_bsubst hσ a h]
  | _, _, _, hσ, .case e l r, h => by
    simp only [opFree, Bool.and_eq_true] at h
    simp [LetCase.LocallyNameless.Tm.bsubst, opFree, opFree_bsubst hσ e h.1.1,
      opFree_bsubst (opFree_upSub hσ) l h.1.2, opFree_bsubst (opFree_upSub hσ) r h.2]
  | _, _, _, hσ, .abort a, h => by simp [LetCase.LocallyNameless.Tm.bsubst, opFree, opFree_bsubst hσ a h]

theorem flat_opFree_bsubst {labels : Nat} : ∀ {n m : Nat} {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m},
    (∀ i, opFree (σ i) = true) → ∀ f : Flat Φ labels n, Flat.opFree f = true → Flat.opFree (f.bsubst σ) = true
  | _, _, _, hσ, .br _ a, h => opFree_bsubst hσ a h
  | _, _, _, hσ, .let₁ a b, h => by
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [Flat.bsubst, Flat.opFree, opFree_bsubst hσ a h.1, flat_opFree_bsubst (opFree_upSub hσ) b h.2]
  | _, _, _, hσ, .let₂ a b, h => by
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [Flat.bsubst, Flat.opFree, opFree_bsubst hσ a h.1,
      flat_opFree_bsubst (opFree_upSub (opFree_upSub hσ)) b h.2]
  | _, _, _, hσ, .case e l r, h => by
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [Flat.bsubst, Flat.opFree, opFree_bsubst hσ e h.1.1, flat_opFree_bsubst (opFree_upSub hσ) l h.1.2,
      flat_opFree_bsubst (opFree_upSub hσ) r h.2]

/-- Specialization by operation-free terms keeps a one-request block one-request. -/
theorem oneRequestBlock_bsubst {labels n m : Nat} {σ : Fin n → LetCase.LocallyNameless.Tm Empty Φ m}
    (hσ : ∀ i, opFree (σ i) = true) (f : Flat Φ labels n) (h : oneRequestBlock f = true) :
    oneRequestBlock (f.bsubst σ) = true := by
  match f, h with
  | .let₁ (.op g x) k, h =>
    simp only [oneRequestBlock, Bool.and_eq_true] at h
    simp [Flat.bsubst, LetCase.LocallyNameless.Tm.bsubst, oneRequestBlock, opFree_bsubst hσ x h.1,
      flat_opFree_bsubst (opFree_upSub hσ) k h.2]

end Syntax

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem opFree_valTm {n : Nat} : ∀ (A : Ty α) (v : CVal α Φ A), opFree (valTm (n := n) A v) = true
  | .unit, _ => rfl
  | .coprod A _, .inl v => by simp [valTm, opFree, opFree_valTm A v]
  | .coprod _ B, .inr v => by simp [valTm, opFree, opFree_valTm B v]
  | .empty, v => (v : PEmpty).elim
  | .base _, _ => rfl
  | .product _ _, _ => rfl

variable {blocks exits c : Nat} {g : FiniteCFG Φ blocks exits c} {β : BoundCtx (Ty α) c}
  {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))

/-- **Per-valuation bridge**: the specialized graph's closed runs have the
typed weak observations of the original graph's runs at that valuation. -/
theorem obs_specialize [DecidableEq α] {ch : Choice α Φ} (htot : ChoiceTotal pe ch) (w : Witness g β R D)
    (hβ : ∀ i, IsEnum (β.get i)) (ρ : BoundEnv (CVal α Φ) β) :
    obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
          (g.bsubst (valσ β ρ)).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  rw [← obs_runTm_graphTm, ← obs_runTm_graphTm, ← graphTm_bsubst]
  let s : LetIter.LocallyNameless.DerivSubst (Γ := (Ctx.nil : Ctx Empty (Ty α))) β BoundCtx.nil
      (fun i => Morphism.CaseIter.embed (valσ β ρ i)) :=
    fun i => Morphism.CaseIter.derivation (valDS β hβ ρ i)
  rw [irun_obs htot (w.graphD.bsubst s) env₀, irun_obs htot w.graphD ρ]
  congr 1
  refine LetIter.LocallyNameless.Derivation.denote_bsubst _ _ _ w.graphD s ρ env₀ fun i => ?_
  rw [Morphism.CaseIter.denote_derivation]
  exact mrun_valD (choiceModel pe ch) (β.get i) (hβ i) (ρ i) env₀

variable [DecidableEq α] {blocks' : Nat} {g' : FiniteCFG Φ blocks' exits c} {R' : Fin blocks' → Ty α}

/-- **Open one-request converse**: graphs with finite enumeration captures. -/
theorem Witness.regionValidity_iff_obs_open_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : Region.HasType β.toList g.erase (List.ofFn D)) (hg' : Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {i : Fin (blocks + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ c} (hentry : g.entry = .br i a)
    (hi : i.val < blocks) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (R ⟨i.val, hi⟩))
    {i' : Fin (blocks' + exits)} {a' : LetCase.LocallyNameless.Tm Empty Φ c} (hentry' : g'.entry = .br i' a')
    (hi' : i'.val < blocks') (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a' (R' ⟨i'.val, hi'⟩))
    (hblk : ∀ j, oneRequestBlock (g.block j) = true) (hblk' : ∀ j, oneRequestBlock (g'.block j) = true) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  constructor
  · intro h ch htot ρ
    exact w.region_obs_eq_of_regionValidity htot w' hg hg' h ρ
  · intro h
    refine w.regionValidity_of_valuations w' hg hg' hβ fun ρ => ?_
    have hσ : ∀ j, opFree (valσ (Φ' := Φ) β ρ j) = true := fun j => opFree_valTm _ _
    let ws := w.bsubst (valDS β hβ ρ)
    let ws' := w'.bsubst (valDS β hβ ρ)
    have es : (g.bsubst (valσ β ρ)).entry = .br i (a.bsubst (valσ β ρ)) := by
      simp [FiniteCFG.bsubst, hentry, Flat.bsubst]
    have es' : (g'.bsubst (valσ β ρ)).entry = .br i' (a'.bsubst (valσ β ρ)) := by
      simp [FiniteCFG.bsubst, hentry', Flat.bsubst]
    obtain ⟨v, hv⟩ := mrun_opFree' (da.bsubst (valDS β hβ ρ)) (opFree_bsubst hσ a hfa) env₀
    obtain ⟨v', hv'⟩ := mrun_opFree' (da'.bsubst (valDS β hβ ρ)) (opFree_bsubst hσ a' hfa') env₀
    have hgs : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (g.bsubst (valσ β ρ)).erase (List.ofFn D) :=
      FiniteCFG.HasType.erase ws.typed
    have hgs' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (g'.bsubst (valσ β ρ)).erase (List.ofFn D) :=
      FiniteCFG.HasType.erase ws'.typed
    have closed : RepairedRegionValidity pe hgs hgs' := (Witness.regionValidity_iff_obs_syntactic hvis ws ws' hgs hgs' hR hR'
      es hi (da.bsubst (valDS β hβ ρ)) (v := v) (fun ch => hv _) es' hi' (da'.bsubst (valDS β hβ ρ))
      (v' := v') (fun ch => hv' _)
      (fun j => oneRequestBlock_bsubst (opFree_upSub hσ) _ (hblk j))
      (fun j => oneRequestBlock_bsubst (opFree_upSub hσ) _ (hblk' j))).mpr fun ch htot => by
        rw [obs_specialize htot w hβ ρ, obs_specialize htot w' hβ ρ]
        exact h ch htot ρ
    have hae := (ws.regionValidity_iff_iterAbortEquiv pe ws' hgs hgs').mp closed
    show LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g R))
      (ITm.bsubst (fun j => Morphism.CaseIter.embed (valσ β ρ j)) (graphTm g' R')) (packedExitType (List.ofFn D))
    rw [graphTm_bsubst, graphTm_bsubst]
    exact hae

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
