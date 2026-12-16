module

public import Silmaril.SSA.RetainedNames.Defs

/-! # The two readings of a lock instruction -/

public section

namespace Silmaril.SSA.RetainedNames.Proofs

open _root_.SSA Nom SepAlg Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

variable (M : Machine 𝔸 S W) (L : Context 𝔸 El W)

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem acq (a : (knownSig 𝔸 S El W).Act) (i : ι) (hop : op a = some (.acq i))
    (b : (knownSig 𝔸 S El W).R a) (hb : ok L a b) (h r h' : W)
    (hr : r ∈ L.guard i) (hj : Join h r h') :
    ∃ O, (untracked M L).step a h = some O ∧ Res.mk ∅ (b, h') ∈ O := by
  rcases a with ⟨k | (j | j), v⟩
  · cases hop
  · cases hop
    exact ⟨_, rfl, L.reply i, r, h', hr, hj, by rw [show b = L.reply i from hb]⟩
  · cases hop

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem rel (a : (knownSig 𝔸 S El W).Act) (i : ι) (hop : op a = some (.rel i))
    (h : W) (hn : (untracked M L).step a h ≠ none) :
    ∃ r h', r ∈ L.guard i ∧ Join h' r h ∧ ∀ b, ok L a b →
      ∃ O, (untracked M L).step a h = some O ∧ Res.mk ∅ (b, h') ∈ O := by
  rcases a with ⟨k | (j | j), v⟩
  · cases hop
  · cases hop
  · cases hop
    have ne := orFault_ne_none (O := exhaleSet (L.family i) h) hn
    obtain ⟨_, x, h', r, hj, hr, _⟩ := ne
    rw [L.single i x r hr] at hr
    have hm : Res.mk ∅ (L.reply i, h') ∈ exhaleSet (L.family i) h :=
      ⟨L.reply i, h', r, hj, hr, by rw [L.nameless, Finset.empty_sdiff]⟩
    refine ⟨r, h', hr, hj, fun b hb => ?_⟩
    rw [show b = L.reply i from hb]
    exact ⟨_, ite_eq_right (Set.nonempty_iff_ne_empty.1 ⟨_, hm⟩), hm⟩

variable {X : Type u} [Nominal 𝔸 X] {K D : Finset 𝔸} {h r h' : W}

theorem take_step (i : ι) (κ : El i → Tree (knownSig 𝔸 S El W).R X)
    (hs : Supports (↑D : Set 𝔸) (Tree.node (R := (knownSig 𝔸 S El W).R)
      ⟨.inr (.take i), L.family i⟩ κ))
    (hh : supp h ⊆ D) (hp : Disjoint (D \ K) (supp r))
    (hr : r ∈ L.guard i) (hj : Join h r h') :
    (M.withKnown El).Step (Tree.node ⟨.inr (.take i), L.family i⟩ κ) (h, Kn.some K)
      (supp r \ (K ∪ supp (L.family i))) (κ (L.reply i)) (h', Kn.some (K ∪ supp r)) := by
  let B := supp r \ (K ∪ supp (L.family i))
  have hd : Disjoint B D := Finset.disjoint_left.2 fun x hx hxD =>
    Finset.disjoint_left.1 hp (Finset.mem_sdiff.2 ⟨hxD, fun hxK =>
      (Finset.mem_sdiff.1 hx).2 (Finset.mem_union_left _ hxK)⟩) (Finset.mem_sdiff.1 hx).1
  have hk : Disjoint B K := Finset.disjoint_left.2 fun _ hx hk =>
    (Finset.mem_sdiff.1 hx).2 (Finset.mem_union_left _ hk)
  have he : supp (𝔸 := 𝔸) (L.reply i, r) = supp r := by
    rw [supp_prod, L.nameless, Finset.empty_union]
  have hm : Res.mk B (L.reply i, (h', Kn.some (K ∪ supp r))) ∈ takeKSet (L.family i) h K :=
    ⟨L.reply i, r, h', hr, hj, by rw [he]; exact hd.mono_right hh, by rw [he]⟩
  refine ⟨⟨.inr (.take i), L.family i⟩, κ, _, L.reply i, rfl, rfl, hm, ?_, ⟨D, hs, hd⟩, ?_, rfl⟩
  · change B ⊆ supp (L.reply i, (h', Kn.some (K ∪ supp r)))
    rw [supp_prod, supp_knownState]
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans
      (Finset.subset_union_right.trans Finset.subset_union_right))
  · rw [supp_knownState]
    exact Finset.disjoint_union_right.2 ⟨hd.mono_right hh, hk⟩

theorem give_step (i : ι) (κ : El i → Tree (knownSig 𝔸 S El W).R X)
    (hs : Supports (↑D : Set 𝔸) (Tree.node (R := (knownSig 𝔸 S El W).R)
      ⟨.inr (.give i), L.family i⟩ κ))
    (hr : r ∈ L.guard i) (hj : Join h' r h) :
    (M.withKnown El).Step (Tree.node ⟨.inr (.give i), L.family i⟩ κ) (h, Kn.some K)
      ∅ (κ (L.reply i)) (h', Kn.some (K ∪ supp r)) := by
  have hm : Res.mk ∅ (L.reply i, (h', Kn.some (K ∪ supp r))) ∈ giveKSet (L.family i) h K :=
    ⟨L.reply i, h', r, hj, hr, by rw [L.nameless, Finset.empty_sdiff]⟩
  exact step_node_empty hs (ite_eq_right (Set.nonempty_iff_ne_empty.1 ⟨_, hm⟩)) hm

end Silmaril.SSA.RetainedNames.Proofs
