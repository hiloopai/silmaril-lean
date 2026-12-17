module

public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms

/-! Reverse a step of Neel Krishnaswami's scheduler with views after a contraction. -/

public section

namespace SSA.SignatureRestriction.Viewed.Proofs

open Nom Machine RAV

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} {hf : f.RetBij} {M : Machine 𝔸 (U.withView 𝔸) W}
  {σ : St 𝔸 S X} {τ : St 𝔸 U X} {w w' : W} {𝒱 : Views 𝔸} {B : Finset 𝔸}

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

/-- Exact back step with unchanged views, memory and newly allocated atoms. -/
theorem step_back_iff (h : PRelab f hf σ τ) {d : St 𝔸 U X × Views 𝔸}
    (hs : RPoolStep M (τ, 𝒱) w B d w') :
    (∃ σ', RPoolStep (M.restrict f.withView) (σ, 𝒱) w B (σ', d.2) w' ∧
      PRelab f hf σ' d.1) ↔ Disjoint B (supp σ) := by
  refine ⟨fun ⟨_, ha, _⟩ => ha.disjoint_st, fun hd => ?_⟩
  cases hs with
  | @base _ _ i _ _ _ _ _ _ b V ht0 ha _ hV =>
    obtain ⟨k, v, κ, ht, he, e⟩ := h.left_act ht0
    obtain ⟨rfl, hv⟩ := ActSig.Act.mk.inj he
    obtain rfl := eq_of_heq hv
    obtain rfl := eq_of_heq e
    have hr := (restrict_actStep hf.withView (a := (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act))
      (b' := (b, V))).mpr ha
    exact ⟨_, .base ht hr hd hV, advance h ht _⟩
  | fork ht0 _ hV hw =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .fork ht (Finset.disjoint_singleton_left.mp hd) hV hw,
      (advance h ht _).addThr _ (hasSupp_sub (St.hasSupp_tree ht) _)⟩
  | join ht0 ha =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .join ht (h.joinReady_iff.mpr ha), (advance h ht _).dropThr _⟩
  | detach ht0 ha =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    have haj := h.joinable_iff.mpr ha
    exact ⟨_, .detach ht haj, (advance h ht _).detach (child haj)⟩
  | newlock ht0 _ hV hw =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .newlock ht (Finset.disjoint_singleton_left.mp hd) hV hw, (advance h ht _).setLock _ _⟩
  | acquire ht0 hl =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .acquire ht (h.lk.symm ▸ hl), (advance h ht _).setLock _ _⟩
  | release ht0 hl =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .release ht (h.lk.symm ▸ hl), (advance h ht _).setLock _ _⟩
  | destroy ht0 hl =>
    obtain ⟨_, ht, rfl⟩ := h.left_thr ht0
    exact ⟨_, .destroy ht (h.lk.symm ▸ hl), (advance h ht _).dropLock _⟩

end SSA.SignatureRestriction.Viewed.Proofs
