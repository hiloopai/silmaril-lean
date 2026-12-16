module

public import Silmaril.SSA.RALockTranslation.Tracked.Defs

/-! Transfer from Neel Krishnaswami's local §8.8 reading with retained
knowledge. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t D K : Finset A}

private theorem supported_tail (hs : Supports (↑D : Set A) c) (hf : supp F ⊆ D) :
    Supports (↑D : Set A) ((trackedBody c).bind (trackedGive F)) := by
  have hc : Supports (↑D : Set A) (trackedBody c) :=
    Tree.mapSig_supports (fun _ _ => rfl) (fun _ _ _ => HEq.rfl) hs
  intro π hπ
  have he := supp_supports F π (fun a ha => hπ a (hf ha))
  rw [Tree.smul_bind, hc π hπ]
  congr 1
  funext x
  unfold trackedGive
  rw [Tree.smul_node]
  refine Tree.node_congr (by change (⟨.inr (.give ()), π • F⟩ : (trackedSig A).Act) = _; rw [he])
    fun _ _ _ => ?_
  rw [Tree.smul_ret, smul_inv_smul]

private theorem give_post {x : X} {p : Heap A} (hf : F.Determinate)
    (hs : Supports (↑D : Set A) (trackedGive F x))
    (h : (tracked A).Good emp (knPost Q) D (trackedGive F x) (p, Kn.some K)) :
    (x, p) ∈ starPost Q (F.sat ()) := by
  have hn : orFault (giveKSet F p K) ≠ none :=
    fun e => h.1 ⟨_, _, _, _, .refl _ _, rfl, e⟩
  obtain ⟨_, _, r, k, hj, hk, _⟩ := orFault_ne_none hn
  have he := giveKSet_eq (K := K) hf hj hk Heap.w1
  let z := (r, Kn.some (K ∪ supp k))
  have st : (tracked A).Step (trackedGive F x) (p, Kn.some K) ∅ (Tree.ret x) z := by
    apply Step.node_empty (b := ()) hs
    · change orFault (giveKSet F p K) = _
      rw [he, orFault, ite_eq_right (Set.singleton_ne_empty _)]
      rfl
    · exact Set.mem_singleton _
  obtain ⟨u, hu, hq⟩ := (h.step st (Finset.disjoint_empty_left _)).2 ∅ x z (.ret _ _)
    (Finset.disjoint_empty_left _)
  obtain rfl := join_func (join_emp _) hu
  exact ⟨r, k, hq.1, hk, hj⟩

private theorem tracked_invert {p : Heap A} (hf : F.Determinate) (hfD : supp F ⊆ D)
    (hk : K ⊆ D) (hs : Supports (↑D : Set A) c)
    (h : (tracked A).Good emp (knPost Q) D ((trackedBody c).bind (trackedGive F)) (p, Kn.some K)) :
    (heapMachine A).Safe {emp} D c p (fun _ => starPost Q (F.sat ())) := by
  refine ⟨fun E u k => D ⊆ E ∧ Supports (↑E : Set A) u ∧
    (tracked A).Good emp (knPost Q) E ((trackedBody u).bind (trackedGive F)) (k, Kn.some K),
    ⟨Finset.Subset.refl _, hs, h⟩, ?_⟩
  rintro E u k ⟨hE, hu, hg⟩
  have htail := supported_tail hu (hfD.trans hE)
  refine ⟨hu, ?_, ?_⟩
  · rintro a rfl
    erw [trackedBody, Tree.mapSig_ret, Tree.ret_bind] at hg htail
    exact give_post hf htail hg
  rintro _ _ f w rfl hj hfw
  obtain rfl := join_func (join_emp k) hj
  have nf (a : (heapSig A).Act) κ (he : u = Tree.node a κ) : (heapMachine A).step a k ≠ none := by
    intro bad
    erw [he, trackedBody, Tree.mapSig_node, Tree.bind_node] at hg
    refine hg.1 ⟨_, _, _, _, .refl _ _, rfl, ?_⟩
    change ((heapMachine A).step a k).map _ = none
    rw [bad]
    rfl
  refine ⟨fun a κ he => (heap_localAct a).persAct.safe (nf a κ he) hfw, ?_⟩
  intro B N u' w' st hd
  have sub : E ⊆ E ∪ supp w ∪ N := Finset.subset_union_left.trans Finset.subset_union_left
  have hs' := supports_mono (t := E ∪ supp w ∪ N)
    (Finset.union_subset_union_left Finset.subset_union_left) (st.supports hu)
  obtain ⟨a, κ, _, _, rfl, ho, hm, hb, _, hw, _⟩ := id st
  have hl := (heap_localAct a).persAct
  have ha := hd.mono_right (supp_subset (Tree.supports_node_act hu))
  obtain ⟨k', hj'⟩ := hl.frame (nf a κ rfl) hfw ho hm hb ha hw
  have alone := hl.step_move Heap.w1 (nf a κ rfl) hfw st.step hj' (join_emp k) (join_emp k')
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
  obtain ⟨O, b, ho, hm, hb, _, hdw, rfl⟩ := alone.node_inv
  have hK := hd.mono_right ((supp_subset (Kn.supports_some K)).trans (hk.trans hE))
  let f' : (trackedSig A).R (trackedAct a) → Tree (trackedSig A).R X :=
    fun b => (trackedBody (κ b)).bind (trackedGive F)
  erw [trackedBody, Tree.mapSig_node, Tree.bind_node] at hg htail
  have step : (tracked A).Step (Tree.node (trackedAct a) f') (k, Kn.some K) B (f' b) (k', Kn.some K) := by
    refine ⟨trackedAct a, f', keepSet O (Kn.some K), b, rfl, ?_, ⟨B, b, k', hm, hK, rfl⟩,
      ?_, ⟨E, htail, hd⟩, ?_, rfl⟩
    · change ((heapMachine A).step a k).map _ = _
      rw [ho]
      rfl
    · change B ⊆ supp (𝔸 := A) (b, k', Kn.some K)
      rw [supp_prod, supp_prod, ← Finset.union_assoc, ← supp_prod]
      exact hb.trans Finset.subset_union_left
    · rw [supp_prod]
      exact Finset.disjoint_union_right.mpr ⟨hdw, hK⟩
  exact ⟨k', emp, k', rfl, join_emp _, hj', hE.trans sub, hs', (hg.step step hd).mono sub⟩

/-- Recover the body contract on every compatible heap whose new
names can be taken with this particular initial knowledge. -/
theorem tracked_at_elim (p : Heap A) (K : Finset A) (hf : F.Determinate)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (htr : (tracked A).Triple (trackedSection F c) {(p, Kn.some K)} (knPost Q)) :
    (heapMachine A).Triple c (star {p} (incoming F (supp p ∪ s ∪ t) K))
      (starPost Q (F.sat ())) := by
  have hq : Supports (↑(t ∪ supp F) : Set A) (starPost Q (F.sat ())) := by
    rw [Finset.coe_union]
    exact supports_starPost ht (fun π hp => F.funSupports π hp ())
  refine Safe.triple₀ heap_equivariant hq ?_
  rintro u ⟨p, k, rfl, ⟨hk, hdis⟩, hj⟩
  let D := supp F ∪ (supp p ∪ s ∪ t)
  have hF : supp F ⊆ D := Finset.subset_union_left
  have hc := supports_mono (t := D) (fun a ha => by simp [D, ha]) hs
  have hd : Supports (↑D : Set A) (trackedSection F c) := by
    intro π hπ
    have he := supp_supports F π (fun a ha => hπ a (hF ha))
    unfold trackedSection
    rw [Tree.smul_node]
    refine Tree.node_congr (by change (⟨.inr (.take ()), π • F⟩ : (trackedSig A).Act) = _; rw [he])
      fun _ _ _ => ?_
    exact supported_tail hc hF π hπ
  have good := htr.good (supports_knPost ht) (h := (p, Kn.some K)) rfl (join_emp _)
    (D := D) (by rw [NomSepAlg.supp_emp, Finset.empty_union]; exact fun a ha => by simp [D, ha])
  have hdB : Disjoint (supp k \ (K ∪ supp F)) D := by
    refine Finset.disjoint_union_right.mpr ⟨?_, hdis⟩
    exact Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ hb)
  let L : Silmaril.SSA.RetainedNames.Context A One (Heap A) :=
    ⟨fun _ => F, fun _ => (), fun _ _ _ _ => rfl, fun _ => supp_unit ()⟩
  have hx : Disjoint (D \ (K ∪ supp F)) (supp k) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp hdB (Finset.mem_sdiff.mpr ⟨hb, (Finset.mem_sdiff.mp ha).2⟩)
      (Finset.mem_sdiff.mp ha).1
  have st := Silmaril.SSA.RetainedNames.take_step (heapMachine A) L () _ hd
    (fun a ha => by simp [D, ha]) hx hk hj
  have he : D ⊆ D ∪ (K ∪ supp k) := Finset.subset_union_left
  exact ⟨_, tracked_invert hf (hF.trans he) Finset.subset_union_right
    (supports_mono he hc) ((good.step st hdB).mono he)⟩

/-- For each fitting guard it suffices to check a single initial known
set. Its union with the family's support must cover any guard name
in the private heap, code or postcondition supports. -/
theorem tracked_cover (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q)
    (tr : ∀ p ∈ P, ∀ k ∈ F.sat (), ∀ u, Join p k u →
      ∃ K, Disjoint (supp k \ (K ∪ supp F)) (supp p ∪ s ∪ t) ∧
        (tracked A).Triple (trackedSection F c) {(p, Kn.some K)} (knPost Q)) :
    (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) := by
  rintro u ⟨p, k, hp, hk, hj⟩
  obtain ⟨K, hdis, htr⟩ := tr p hp k hk u hj
  exact tracked_at_elim p K hf hs ht htr u ⟨p, k, rfl, ⟨hk, hdis⟩, hj⟩

/-- A local triple for *every* initial finite known set entails the
ordinary separated body triple. No support bound on names in a guard heap. -/
theorem tracked_elim (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q)
    (tr : (tracked A).Triple (trackedSection F c) (kn P) (knPost Q)) :
    (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) := by
  refine tracked_cover hf hs ht fun p hp k _ _ _ => ⟨supp k, ?_, ?_⟩
  · rw [Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left]
    exact Finset.disjoint_empty_left _
  · rintro _ rfl
    exact tr _ ⟨hp, _, rfl⟩

/-- Convert the §8.8 premise to the §8.7 premise used by either translation. -/
theorem untrack_section (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q)
    (tr : (tracked A).Triple (trackedSection F c) (kn P) (knPost Q)) :
    (heapThreads A).Triple (heapSection F c) P Q := by
  exact (section_iff hf hs ht).mpr (tracked_elim hf hs ht tr)

end SSA.RALockTranslation.Proofs
