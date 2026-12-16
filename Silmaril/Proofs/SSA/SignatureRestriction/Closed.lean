module

public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms
public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolClosedStuck.Thms

/-!
SC scheduler states. We reuse Neel Krishnaswami's state relation and update
lemmas from the RA comparison. Freshness in the reverse direction concerns
the actual names made by the step.
-/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Machine
open RAV (PRelab)

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} {hf : f.RetBij} {M : Machine 𝔸 U W}
  {σ σ' : St 𝔸 S X} {τ τ' : St 𝔸 U X} {w w' : W} {B : Finset 𝔸}

private theorem advance (h : PRelab f hf σ τ) {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node a κ)) (b : (thrSig 𝔸 S).R a) :
    PRelab f hf (σ.setTree i (κ b)) (τ.setTree i (Tree.relabel₀ f hf (κ b))) :=
  h.setTree (St.mem_threads.mpr ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) b)

omit [Infinite 𝔸] in
private theorem child {i : Thr 𝔸} {c : Tree (thrSig 𝔸 S).R X} {a : 𝔸}
    (ha : σ.Joinable a) : Sum.inl a ∈ (σ.setTree i c).threads := by
  rw [St.threads_setTree]
  obtain ⟨e, he⟩ := ha
  exact St.mem_threads.mpr ⟨e.1, by rw [St.tree_inl, he]; rfl⟩

theorem closed_step (h : PRelab f hf σ τ) (hs : (M.restrict f).PoolStep σ w B σ' w') :
    ∃ τ', M.PoolStep τ w B τ' w' ∧ PRelab f hf σ' τ' := by
  cases hs with
  | @base i k v κ _ _ _ b ht ha hd =>
    obtain ⟨z, rfl⟩ := (hf k).2 b
    exact ⟨_, .base (h.tree_act ht) ((restrict_actStep hf).mp ha) (hd.mono_right h.supp_le),
      advance h ht _⟩
  | fork ht ha hw =>
    exact ⟨_, .fork (h.tree_thr ht) (fun e => ha (h.supp_le e)) hw,
      (advance h ht _).addThr _ (hasSupp_sub (St.hasSupp_tree ht) _)⟩
  | join ht ha => exact ⟨_, .join (h.tree_thr ht) (h.joinReady_iff.mp ha), (advance h ht _).dropThr _⟩
  | detach ht ha =>
    exact ⟨_, .detach (h.tree_thr ht) (h.joinable_iff.mp ha), (advance h ht _).detach (child ha)⟩
  | newlock ht ha hw =>
    exact ⟨_, .newlock (h.tree_thr ht) (fun e => ha (h.supp_le e)) hw, (advance h ht _).setLock _ _⟩
  | acquire ht hl => exact ⟨_, .acquire (h.tree_thr ht) (h.lk ▸ hl), (advance h ht _).setLock _ _⟩
  | release ht hl => exact ⟨_, .release (h.tree_thr ht) (h.lk ▸ hl), (advance h ht _).setLock _ _⟩
  | destroy ht hl => exact ⟨_, .destroy (h.tree_thr ht) (h.lk ▸ hl), (advance h ht _).dropLock _⟩

/-- Necessary and sufficient to lift this very step with the same new names. -/
theorem closed_step_back_iff (h : PRelab f hf σ τ) (hs : M.PoolStep τ w B τ' w') :
    (∃ σ', (M.restrict f).PoolStep σ w B σ' w' ∧ PRelab f hf σ' τ') ↔
      Disjoint B (supp σ) := by
  refine ⟨fun ⟨_, ha, _⟩ => ha.disjoint_st, fun hd => ?_⟩
  cases hs with
  | base ht0 ha _ =>
    obtain ⟨k, v, κ, ht, he, e⟩ := h.left_act ht0
    obtain ⟨rfl, hv⟩ := ActSig.Act.mk.inj he
    obtain rfl := eq_of_heq hv
    obtain rfl := eq_of_heq e
    exact ⟨_, .base ht ((restrict_actStep hf).mpr ha) hd, advance h ht _⟩
  | fork ht0 _ hw =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .fork ht (Finset.disjoint_singleton_left.mp hd) hw,
      (advance h ht _).addThr _ (hasSupp_sub (St.hasSupp_tree ht) _)⟩
  | join ht0 ha =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .join ht (h.joinReady_iff.mpr ha), (advance h ht _).dropThr _⟩
  | detach ht0 ha =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    have haj := h.joinable_iff.mpr ha
    exact ⟨_, .detach ht haj, (advance h ht _).detach (child haj)⟩
  | newlock ht0 _ hw =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .newlock ht (Finset.disjoint_singleton_left.mp hd) hw, (advance h ht _).setLock _ _⟩
  | acquire ht0 hl =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .acquire ht (h.lk.symm ▸ hl), (advance h ht _).setLock _ _⟩
  | release ht0 hl =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .release ht (h.lk.symm ▸ hl), (advance h ht _).setLock _ _⟩
  | destroy ht0 hl =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .destroy ht (h.lk.symm ▸ hl), (advance h ht _).dropLock _⟩

theorem closed_fault (h : PRelab f hf σ τ) : (M.restrict f).PoolFault σ w ↔ M.PoolFault τ w := by
  constructor
  · intro hs; cases hs with
    | base ht hb => exact .base (h.tree_act ht) ((M.restrict_step_eq_none f _ w).mp hb)
    | join ht ha => exact .join (h.tree_thr ht) (mt h.joinable_iff.mpr ha)
    | detach ht ha => exact .detach (h.tree_thr ht) (mt h.joinable_iff.mpr ha)
    | acquire ht hl => exact .acquire (h.tree_thr ht) (h.lk ▸ hl)
    | release ht hl => exact .release (h.tree_thr ht) (h.lk ▸ hl)
    | destroy ht hl => exact .destroy (h.tree_thr ht) (h.lk ▸ hl)
  · intro hs; cases hs with
    | base ht0 hb =>
      obtain ⟨k, v, _, ht, he, _⟩ := h.left_act ht0
      obtain ⟨rfl, hv⟩ := ActSig.Act.mk.inj he
      obtain rfl := eq_of_heq hv
      exact .base ht ((M.restrict_step_eq_none f ⟨k, v⟩ w).mpr hb)
    | join ht ha => exact .join (h.left_thr ht).choose_spec.1 (mt h.joinable_iff.mp ha)
    | detach ht ha => exact .detach (h.left_thr ht).choose_spec.1 (mt h.joinable_iff.mp ha)
    | acquire ht hl => exact .acquire (h.left_thr ht).choose_spec.1 (h.lk.symm ▸ hl)
    | release ht hl => exact .release (h.left_thr ht).choose_spec.1 (h.lk.symm ▸ hl)
    | destroy ht hl => exact .destroy (h.left_thr ht).choose_spec.1 (h.lk.symm ▸ hl)

theorem closed_stuck (h : PRelab f hf σ τ) : (M.restrict f).PoolStuck σ w ↔ M.PoolStuck τ w := by
  unfold PoolStuck
  refine or_congr (and_congr (not_congr (exists_congr fun _ => h.done_iff))
    (forall_congr' fun _ => not_congr h.enabled_iff)) ?_
  constructor
  · rintro ⟨i, k, v, κ, ht, hb⟩
    exact ⟨i, _, _, _, h.tree_act ht, (M.restrict_step_eq_some_empty f ⟨k, v⟩ w).mp hb⟩
  · rintro ⟨i, k', v', κ', ht', hb⟩
    obtain ⟨k, v, κ, ht, he, _⟩ := h.left_act ht'
    obtain ⟨rfl, hv⟩ := ActSig.Act.mk.inj he
    obtain rfl := eq_of_heq hv
    exact ⟨i, k, v, κ, ht, (M.restrict_step_eq_some_empty f ⟨k, v⟩ w).mpr hb⟩

end SSA.SignatureRestriction.Proofs
