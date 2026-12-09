module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Thms

/-! # Proofs: the observational converse for single-block request chains -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {exits : Nat} {D : Fin exits → Ty α}

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "PB" => packedExitType (List.ofFn D)
local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- A syntactic one-request segment runs as one exchange in its phase. -/
theorem phaseD_step (hvis : ∀ f : Φ, ¬ IsPure pe f) {A M : Ty α} {s : Flat Φ (1 + exits) 1}
    (w : Body Φ (append ![M] D) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) s) (hs : oneRequestBlock s = true)
    (dflt : CVal α Φ A → CVal α Φ (flatTy ![M] D)) : PhaseOneStep pe (phaseD w) := by
  obtain ⟨req, K, h⟩ := oneExAt_dispLD (Φ := Φ) (pe := pe) (T := flatTy ![M] D) [A]
    (fun _ _ k => underIterL k (flatL (blocks := 1) s))
    (fun _ h xs => castCtxLD (List.getElem_singleton h).symm (underIterLD w.letD xs)) (fun i hi xs => by
      refine oneExAt_castCtx _ _ ?_
      obtain ⟨rq, Kq, hq⟩ := phaseOneStep_block hvis s w.letD hs dflt
      exact ⟨rq, Kq, fun ch ρ v => (mrun_underIterLD _ _ xs ρ v).trans (hq ch v)⟩) []
  exact ⟨req, K, fun ch s => h ch env₀ s⟩

variable {S : Ty α}

/-- **The phase witnesses survive the split**: syntactic one-request
segments give #7913's per-phase witnesses. -/
theorem SegChain.steps (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB)) :
    ∀ {A : Ty α} (c : SegChain Φ D S A), c.OneRequest → c.pchain.Steps pe ∧ PhaseOneStep pe c.qD
  | _, .last w, h => ⟨trivial, phaseD_step hvis w (h _ (by simp [SegChain.segs])) fun _ => .inl (Classical.choice hD)⟩
  | _, .cons _ w rest, h =>
    have ih := SegChain.steps hvis hD rest fun s hs => h s (by simp [SegChain.segs, hs])
    ⟨⟨phaseD_step hvis w (h _ (by simp [SegChain.segs])) fun _ => .inl (Classical.choice hD), ih.1⟩, ih.2⟩

omit [HasEff Φ ε] in
/-- Enumeration intermediates give enumeration phase states. -/
theorem SegChain.pchain_enum : ∀ {A : Ty α} (c : SegChain Φ D S A), c.Enum → c.pchain.Enum
  | _, .last _, _ => trivial
  | _, .cons _ _ rest, h => ⟨.coprod h.1 .empty, SegChain.pchain_enum rest h.2⟩

omit [HasEff Φ ε] in
theorem embed_graphBodyL_chain (c : SegChain Φ D S S) (a : LTm 0) :
    Morphism.CaseIter.embed (graphBodyL (chainGraph c a) ![S]) = phaseTm (flatTm (blocks := 1) c.code) := by
  rw [← embed_phaseL S c.code]
  rfl

/-- **The compiled one-block graph is the batched phase chain**, natively. -/
theorem chainGraph_equiv_batch (c : SegChain Φ D S S) {a : LTm 0} (da : LDer BoundCtx.nil a S) :
    LetIter.LocallyNameless.Equiv pe Γ₀ BoundCtx.nil (graphTm (chainGraph c a) ![S])
      (.iter (Morphism.CaseIter.embed (injL 0 a)) ((c.pchain.toChain c.q).batch (.bv 0))) PB := by
  have hA := Positional.Iter.ofFn_at ![S] 0 rfl
  have E := graphTm_equiv_loop (pe := pe) (chainGraphW c da) (i := 0) (a := a) rfl (by simp) hA da
  rw [embed_graphBodyL_chain] at E
  refine E.trans (.iter (.refl (Morphism.CaseIter.embed_hasType (injLD 0 hA da).toHasType)) ?_)
  exact chain_equiv c

omit [HasEff Φ ε] in
theorem isEnum_packed_one {A : Ty α} (h : IsEnum A) : IsEnum (packedExitType [A]) := .coprod h .empty

variable [DecidableEq α] {S' : Ty α}

/-- **Observational converse for single-block request chains.** -/
theorem chainGraph_regionValidity_iff_obs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f) (hD : Nonempty (CVal α Φ PB))
    (c : SegChain Φ D S S) (c' : SegChain Φ D S' S') (hS : IsEnum S) (hS' : IsEnum S')
    (hE : c.Enum) (hE' : c'.Enum) (hone : c.OneRequest) (hone' : c'.OneRequest)
    {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    {v : CVal α Φ S} {v' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (chainGraph c a).erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (chainGraph c' a').erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) (chainGraph c a).erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
          (chainGraph c' a').erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  rw [(chainGraphW c da).regionValidity_iff_iterAbortEquiv pe (chainGraphW c' da') hg hg']
  constructor
  · intro h ch htot
    exact (chainGraphW c da).region_obs_eq_of_abortEquiv htot (chainGraphW c' da') h env₀
  · intro h
    have hA := Positional.Iter.ofFn_at ![S] 0 rfl
    have hA' := Positional.Iter.ofFn_at ![S'] 0 rfl
    obtain ⟨s₀, hs₀⟩ := mrun_injLD (pe := pe) 0 hA da ha
    obtain ⟨s₀', hs₀'⟩ := mrun_injLD (pe := pe) 0 hA' da' ha'
    have E := chainGraph_equiv_batch (pe := pe) c da
    have E' := chainGraph_equiv_batch (pe := pe) c' da'
    obtain ⟨hs, hq⟩ := SegChain.steps hvis hD c hone
    obtain ⟨hs', hq'⟩ := SegChain.steps hvis hD c' hone'
    have B := PChain.batched_abortEquiv_iff_obsRuns hvis (isEnum_packed_one hS) (isEnum_packed_one hS')
      c.pchain c'.pchain (SegChain.pchain_enum c hE) (SegChain.pchain_enum c' hE') c.qD c'.qD hs hq hs' hq'
      (injLD 0 hA da) (injLD 0 hA' da') hs₀ hs₀'
    rw [← PChain.embed_lbatch c.pchain c.q, ← PChain.embed_lbatch c'.pchain c'.q] at B
    rw [← PChain.embed_lbatch c.pchain c.q] at E
    rw [← PChain.embed_lbatch c'.pchain c'.q] at E'
    have DL := IDer.iter (Morphism.CaseIter.derivation (injLD 0 hA da))
      (Morphism.CaseIter.derivation (PChain.batchD c.pchain c.qD))
    have DL' := IDer.iter (Morphism.CaseIter.derivation (injLD 0 hA' da'))
      (Morphism.CaseIter.derivation (PChain.batchD c'.pchain c'.qD))
    have o₁ := obsRuns_of_abortEquiv DL (chainGraphW c da).graphD (.equiv E.symm)
    have o₂ := obsRuns_of_abortEquiv (chainGraphW c' da').graphD DL' (.equiv E')
    have hobs : ObsRuns pe BoundCtx.nil
        (.iter (Morphism.CaseIter.embed (injL 0 a)) (Morphism.CaseIter.embed (PChain.lbatch c.pchain c.q)))
        (.iter (Morphism.CaseIter.embed (injL 0 a')) (Morphism.CaseIter.embed (PChain.lbatch c'.pchain c'.q))) PB := by
      intro ch htot ρ hρ
      have e : ρ = env₀ := funext fun j => j.elim0
      subst e
      refine (o₁ ch htot env₀ hρ).trans (Eq.trans ?_ (o₂ ch htot env₀ hρ))
      rw [obs_runTm_graphTm, obs_runTm_graphTm]
      exact h ch htot
    have A₁ : LetIter.LocallyNameless.AbortEquiv pe Γ₀ BoundCtx.nil (graphTm (chainGraph c a) ![S])
        (.iter (Morphism.CaseIter.embed (injL 0 a)) (Morphism.CaseIter.embed (PChain.lbatch c.pchain c.q))) PB :=
      .equiv E
    exact A₁.trans ((B.mpr hobs).trans (.equiv E'.symm))

/-- **A one-request-block graph against a single-block request chain.** -/
theorem oneRequest_chainGraph_regionValidity_iff_obs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (hD : Nonempty (CVal α Φ PB)) {blocks : Nat} {R : Fin blocks → Ty α} {g : FiniteCFG Φ blocks exits 0}
    (w : Witness g BoundCtx.nil R D) (hR : ∀ j, IsEnum (R j)) (hblk : ∀ j, oneRequestBlock (g.block j) = true)
    {i : Fin (blocks + exits)} {b : LTm 0} (hentry : g.entry = .br i b) (hi : i.val < blocks)
    (db : LDer BoundCtx.nil b (R ⟨i.val, hi⟩)) {u : CVal α Φ (R ⟨i.val, hi⟩)}
    (hb : ∀ ch, mrun (choiceModel pe ch) db env₀ = pure u)
    (c : SegChain Φ D S S) (hS : IsEnum S) (hE : c.Enum) (hone : c.OneRequest)
    {a : LTm 0} (da : LDer BoundCtx.nil a S) {v : CVal α Φ S} (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList (chainGraph c a).erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase
          >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
        obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
          (chainGraph c a).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  have hA := Positional.Iter.ofFn_at ![S] 0 rfl
  obtain ⟨s₀, hs₀⟩ := mrun_injLD (pe := pe) 0 hA da ha
  obtain ⟨hs, hq⟩ := SegChain.steps hvis hD c hone
  have E := chainGraph_equiv_batch (pe := pe) c da
  have G := graph_batched_abortEquiv_iff_obs hvis w hR hentry hi db hb (fun j => w.block_phaseOneStep hvis j (hblk j))
    (isEnum_packed_one hS) c.pchain (SegChain.pchain_enum c hE) c.qD hs hq (injLD 0 hA da) hs₀
  rw [← PChain.embed_lbatch c.pchain c.q] at E G
  have DL := IDer.iter (Morphism.CaseIter.derivation (injLD 0 hA da))
    (Morphism.CaseIter.derivation (PChain.batchD c.pchain c.qD))
  have o := obsRuns_of_abortEquiv DL (chainGraphW c da).graphD (.equiv E.symm)
  have hob : ∀ ch, ChoiceTotal pe ch →
      obs PB (runTm (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
        (.iter (Morphism.CaseIter.embed (injL 0 a)) (Morphism.CaseIter.embed (PChain.lbatch c.pchain c.q)))) =
      obs PB ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
          (chainGraph c a).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := fun ch htot => by
    rw [o ch htot env₀ (fun j => j.elim0), obs_runTm_graphTm]
  rw [w.regionValidity_iff_iterAbortEquiv pe (chainGraphW c da) hg hg']
  have A₁ : LetIter.LocallyNameless.AbortEquiv pe Γ₀ BoundCtx.nil (graphTm (chainGraph c a) ![S])
      (.iter (Morphism.CaseIter.embed (injL 0 a)) (Morphism.CaseIter.embed (PChain.lbatch c.pchain c.q))) PB :=
    .equiv E
  constructor
  · intro h ch htot
    exact w.region_obs_eq_of_abortEquiv htot (chainGraphW c da) h env₀
  · intro h
    have h' := G.mpr fun ch htot => (h ch htot).trans (hob ch htot).symm
    exact h'.trans A₁.symm

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
