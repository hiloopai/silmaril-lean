module

public import Silmaril.SSA.RALockTranslation.Lift.Defs

/-! Whole-tree inclusion in Neel Krishnaswami's local thread machine.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom Machine SepAlg

variable {A W X Srt : Type} {S : ActSig.{0}} {El : Srt → Type}
  [DecidableEq A] [Infinite A] [∀ s, Nominal A (El s)] [NomSepAlg A W]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} [Nominal A X]

omit [DecidableEq A] [Infinite A] in
/-- Renaming commutes with embedding, so no new support is needed. -/
theorem smul_embed (π : FinPerm A) (c : Tree S.R X) :
    π • embed A W El c = embed A W El (π • c) := by
  apply Tree.smul_mapSig <;> intros <;> rfl

omit [DecidableEq A] [Infinite A] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- Lift an action discipline pointwise, on all branches. -/
theorem acts_embed {P : S.Act → Prop} {T : (threadSig A S El W).Act → Prop}
    (hb : ∀ a, P a → T (baseAct A W El a)) {c : Tree S.R X} (hc : Acts P c) :
    Acts T (embed A W El c) := by
  refine ⟨fun u => ∃ t, Acts P t ∧ u = embed A W El t, ⟨c, hc, rfl⟩, ?_⟩
  rintro _ a κ ⟨t, ht, rfl⟩ e
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨b, f, rfl⟩
  · erw [embed, Tree.mapSig_bot] at e
    exact (Tree.bot_ne_node _ _ e).elim
  · erw [embed, Tree.mapSig_ret] at e
    exact (Tree.ret_ne_node _ _ _ e).elim
  erw [embed, Tree.mapSig_node] at e
  obtain rfl := Tree.node_act_inj e
  obtain rfl := Tree.node_inj e
  exact ⟨hb b ht.node.1, fun r => ⟨f r, ht.node.2 r, rfl⟩⟩

/-- Preserve the shared invariant, changing name set and framed safety of a memory tree. -/
theorem safe_embed {I : Set W} {Q : Finset A → Set (X × W)} {D : Finset A}
    {c : Tree S.R X} {w : W} (h : M.Safe I D c w Q) :
    ((M.withGhost El).withTake El).Safe I D (embed A W El c) w Q := by
  refine ⟨fun E u p => ∃ t, M.Safe I E t p Q ∧ u = embed A W El t, ⟨c, h, rfl⟩, ?_⟩
  rintro E _ p ⟨t, ht, rfl⟩
  refine ⟨fun π hf => by rw [smul_embed, ht.supports π hf], ?_, ?_⟩
  · intro x hx
    exact ht.unfold.2.1 x (Tree.mapSig_eq_ret_iff.mp hx)
  intro s ps g z hi hj hg
  obtain ⟨hn, hk⟩ := ht.unfold.2.2 s ps g z hi hj hg
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, f, rfl⟩
  · erw [embed, Tree.mapSig_bot]
    exact ⟨fun _ _ he => (Tree.bot_ne_node _ _ he).elim,
      fun _ _ _ _ ⟨_, _, _, _, he, _⟩ => (Tree.bot_ne_node _ _ he).elim⟩
  · erw [embed, Tree.mapSig_ret]
    exact ⟨fun _ _ he => (Tree.ret_ne_node _ _ _ he).elim,
      fun _ _ _ _ ⟨_, _, _, _, he, _⟩ => (Tree.ret_ne_node _ _ _ he).elim⟩
  erw [embed, Tree.mapSig_node]
  refine ⟨fun _ _ he => by rw [← Tree.node_act_inj he]; exact hn a f rfl, ?_⟩
  rintro B N _ z' ⟨b, κ, O, v, he, ho, hm, hb, _, hz, rfl, en⟩ hd
  obtain rfl := Tree.node_act_inj he
  obtain rfl := Tree.node_inj he
  have st : M.StepN (Tree.node a f) z B N (f v) z' :=
    ⟨a, f, O, v, rfl, ho, hm, hb, ⟨E, ht.supports, hd⟩, hz, rfl, en⟩
  obtain ⟨p', s', ps', hi', hj', hg', ht'⟩ := hk _ _ _ _ st hd
  exact ⟨p', s', ps', hi', hj', hg', f v, ht', rfl⟩

/-- Lift a supported thread built from local base actions, including infinite trees. -/
theorem thread_embed {B : S.Act → Prop} {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (eqv : M.Equivariant) (w1 : NomSepAlg.W1 A W) (ha : ∀ a, B a → M.LocalAct a)
    (h : M.Thread B c P Q) :
    ((M.withGhost El).withTake El).Thread (TAct El M) (embed A W El c) P Q := by
  obtain ⟨s, hs⟩ := h.sup
  obtain ⟨t, ht⟩ := h.supQ
  refine ⟨acts_embed ?_ h.acts, ?_, ⟨s, fun π hf => by rw [smul_embed, hs π hf]⟩, h.supQ⟩
  · intro a hb
    exact TAct.base _ (GAct.loc (GLocal.base a (ha a hb)))
  refine Safe.triple₀ (withTake_equivariant (withGhost_equivariant eqv)) ht fun w hw => ?_
  exact ⟨s ∪ t, safe_embed (h.triple.safe w1 (fun a hb => (ha a hb).persAct) h.acts ht
    (supports_mono Finset.subset_union_left hs) Finset.subset_union_right hw)⟩

end SSA.RALockTranslation.Proofs
