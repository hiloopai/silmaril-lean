module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Runs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain

/-! # Proofs: observational converse for one-request-block flat graphs -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "RT" => Tree (Event Φ (RAtom α Φ)) (_root_.Silmaril.Isotope.Value (RAtom α Φ))
local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem isEnum_packed : ∀ (Ls : List (Ty α)), (∀ A ∈ Ls, IsEnum A) → IsEnum (packedExitType Ls)
  | [], _ => .empty
  | A :: Ls, h => .coprod (h A (by simp)) (isEnum_packed Ls fun B hB => h B (by simp [hB]))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem isEnum_packed_ofFn {n : Nat} (R : Fin n → Ty α) (h : ∀ j, IsEnum (R j)) :
    IsEnum (packedExitType (List.ofFn R)) :=
  isEnum_packed _ fun A hA => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
    exact h j

variable {blocks exits : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α} {g : FiniteCFG Φ blocks exits 0}

/-- The graph's compiled loop, its derivation, its one-request run and its start. -/
theorem graph_loop (w : Witness g BoundCtx.nil R D) {i : Fin (blocks + exits)} {a : LTm 0}
    (hentry : g.entry = .br i a) (hi : i.val < blocks) (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩))
    {v : CVal α Φ (R ⟨i.val, hi⟩)} (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    (hblk : ∀ j, PhaseOneStep pe (w.block j).letD) :
    ∃ (s : LTm 0) (ds : LDer BoundCtx.nil s (packedExitType (List.ofFn R))) (s₀ : CVal α Φ (packedExitType (List.ofFn R)))
      (req : CVal α Φ (packedExitType (List.ofFn R)) → LetCase.Structural.Finite.Stop.PureAtom.CCall α Φ)
      (K : CVal α Φ (packedExitType (List.ofFn R)) → LetCase.Structural.Finite.Stop.PureAtom.CEvent α Φ →
        CVal α Φ (packedExitType (List.ofFn D)) ⊕ CVal α Φ (packedExitType (List.ofFn R))),
      LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
        (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed (graphBodyL g R))) (packedExitType (List.ofFn D)) ∧
      (∀ ch, mrun (choiceModel pe ch) ds env₀ = pure s₀) ∧
      ∀ ch s, mrun (choiceModel pe ch) (graphBodyD w) (env₀.snoc s) = oneStep req K s := by
  have hA := Positional.Iter.ofFn_at R ⟨i.val, hi⟩ rfl
  obtain ⟨s₀, hs₀⟩ := mrun_injLD (pe := pe) i.val hA da ha
  obtain ⟨req, K, hK⟩ := graphBody_oneStep w hblk
  exact ⟨_, injLD i.val hA da, s₀, req, K, graphTm_equiv_loop w hentry hi hA da, hs₀, hK⟩

variable [DecidableEq α] {blocks' : Nat} {R' : Fin blocks' → Ty α} {g' : FiniteCFG Φ blocks' exits 0}

theorem Witness.regionValidity_iff_obs_oneRequest_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g BoundCtx.nil R D) (w' : Witness g' BoundCtx.nil R' D)
    (hg : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (blocks' + exits)} {a' : LTm 0} (hentry' : g'.entry = .br i' a') (hi' : i'.val < blocks')
    (da' : LDer BoundCtx.nil a' (R' ⟨i'.val, hi'⟩)) {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)}
    (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (hblk : ∀ j, PhaseOneStep pe (w.block j).letD) (hblk' : ∀ j, PhaseOneStep pe (w'.block j).letD) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
        obs (packedExitType (List.ofFn D))
          ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) := by
  obtain ⟨s, ds, s₀, req, K, E, hs, hK⟩ := graph_loop w hentry hi da ha hblk
  obtain ⟨s', ds', s₀', req', K', E', hs', hK'⟩ := graph_loop w' hentry' hi' da' ha' hblk'
  have DL := IDer.iter (Morphism.CaseIter.derivation ds) (Morphism.CaseIter.derivation (graphBodyD w))
  have DL' := IDer.iter (Morphism.CaseIter.derivation ds') (Morphism.CaseIter.derivation (graphBodyD w'))
  rw [w.regionValidity_iff_iterAbortEquiv pe w' hg hg']
  constructor
  · intro h ch htot
    exact w.region_obs_eq_of_abortEquiv htot w' h env₀
  · intro h
    have o₁ := obsRuns_of_abortEquiv DL w.graphD (.equiv E.symm)
    have o₂ := obsRuns_of_abortEquiv w'.graphD DL' (.equiv E')
    have hobs : ObsRuns pe BoundCtx.nil
        (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed (graphBodyL g R)))
        (.iter (Morphism.CaseIter.embed s') (Morphism.CaseIter.embed (graphBodyL g' R')))
        (packedExitType (List.ofFn D)) := by
      intro ch htot ρ hρ
      have e : ρ = env₀ := funext fun j => j.elim0
      subst e
      refine (o₁ ch htot env₀ hρ).trans (Eq.trans ?_ (o₂ ch htot env₀ hρ))
      rw [obs_runTm_graphTm, obs_runTm_graphTm]
      exact h ch htot
    have T := iter_abortEquiv_of_obsRuns_oneStep hvis (isEnum_packed_ofFn R hR) (isEnum_packed_ofFn R' hR') ds ds'
      (graphBodyD w) (graphBodyD w') hs hs' hK hK' hobs
    have A₁ : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
        (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed (graphBodyL g R))) (packedExitType (List.ofFn D)) :=
      .equiv E
    exact A₁.trans (T.trans (.equiv E'.symm))

/-- A one-request-block graph against a batched phase-chain program (#7913). -/
theorem graph_batched_abortEquiv_iff_obs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (w : Witness g BoundCtx.nil R D) (hR : ∀ j, IsEnum (R j))
    {i : Fin (blocks + exits)} {a : LTm 0} (hentry : g.entry = .br i a) (hi : i.val < blocks)
    (da : LDer BoundCtx.nil a (R ⟨i.val, hi⟩)) {v : CVal α Φ (R ⟨i.val, hi⟩)}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    (hblk : ∀ j, PhaseOneStep pe (w.block j).letD)
    {S L : Ty α} (hS : IsEnum S) (pc : PChain α Φ (packedExitType (List.ofFn D)) S L) (hE : pc.Enum) {q : LTm 1}
    (dq : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q (.coprod (packedExitType (List.ofFn D)) S))
    (hs : pc.Steps pe) (hq : PhaseOneStep pe dq)
    {b : LTm 0} (db : LDer BoundCtx.nil b S) {u : CVal α Φ S} (hb : ∀ ch, mrun (choiceModel pe ch) db env₀ = pure u) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
        (.iter (Morphism.CaseIter.embed b) ((pc.toChain q).batch (.bv 0))) (packedExitType (List.ofFn D)) ↔
      ∀ ch, ChoiceTotal pe ch →
        obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) : RT)) =
          obs (packedExitType (List.ofFn D)) (runTm (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil))
            (.iter (Morphism.CaseIter.embed b) ((pc.toChain q).batch (.bv 0)))) := by
  obtain ⟨s, ds, s₀, req, K, E, hs₀, hK⟩ := graph_loop w hentry hi da ha hblk
  rw [← PChain.embed_lbatch pc q]
  have DL := IDer.iter (Morphism.CaseIter.derivation ds) (Morphism.CaseIter.derivation (graphBodyD w))
  have DP := IDer.iter (Morphism.CaseIter.derivation db) (Morphism.CaseIter.derivation (PChain.batchD pc dq))
  have DT := IDer.iter (Morphism.CaseIter.derivation (PChain.entryD pc db))
    (Morphism.CaseIter.derivation (PChain.splitTopD pc dq))
  have EP : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed b) (Morphism.CaseIter.embed (PChain.lbatch pc q)))
      (.iter (Morphism.CaseIter.embed (PChain.entryTop pc b)) (Morphism.CaseIter.embed (PChain.splitTop pc q)))
      (packedExitType (List.ofFn D)) := by
    rw [PChain.embed_lbatch, PChain.embed_entryTop pc q, PChain.embed_splitTop]
    exact LetIter.LocallyNameless.Regroup.Chain.regroup_abortEquiv (PChain.toChain_wt pc dq)
      (Morphism.CaseIter.embed_hasType db.toHasType)
  have A₁ : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed (graphBodyL g R))) (packedExitType (List.ofFn D)) :=
    .equiv E
  constructor
  · intro h ch htot
    have := obs_eq_of_abortEquiv htot w.graphD DP h env₀
    rw [obs_runTm_graphTm] at this
    exact this
  · intro h
    have o₁ := obsRuns_of_abortEquiv DL w.graphD A₁.symm
    have o₂ := obsRuns_of_abortEquiv DP DT EP
    have hobs : ObsRuns pe BoundCtx.nil
        (.iter (Morphism.CaseIter.embed s) (Morphism.CaseIter.embed (graphBodyL g R)))
        (.iter (Morphism.CaseIter.embed (PChain.entryTop pc b)) (Morphism.CaseIter.embed (PChain.splitTop pc q)))
        (packedExitType (List.ofFn D)) := by
      intro ch htot ρ hρ
      have e : ρ = env₀ := funext fun j => j.elim0
      subst e
      refine (o₁ ch htot env₀ hρ).trans (Eq.trans ?_ (o₂ ch htot env₀ hρ))
      rw [obs_runTm_graphTm]
      exact h ch htot
    obtain ⟨reqP, KP, hKP⟩ := PChain.steps_splitTopD pc dq hs hq
    obtain ⟨e₀, he⟩ := PChain.mrun_entryD pc db hb
    have T := iter_abortEquiv_of_obsRuns_oneStep (req := req) (K := K) (req' := reqP) (K' := KP) hvis
      (isEnum_packed_ofFn R hR) (PChain.enum_state pc hE hS) ds (PChain.entryD pc db) (graphBodyD w)
      (PChain.splitTopD pc dq) hs₀ he hK hKP hobs
    exact A₁.trans (T.trans EP.symm)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
