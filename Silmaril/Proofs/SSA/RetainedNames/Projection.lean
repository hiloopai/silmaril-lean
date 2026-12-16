module

public import Silmaril.SSA.RetainedNames.Reading

/-! # Replaying one shared step on a private part -/

public section

namespace Silmaril.SSA.RetainedNames.Proofs

open _root_.SSA Nom SepAlg Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W ι : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {El : ι → Type u} [∀ i, Nominal 𝔸 (El i)]

variable {M : Machine 𝔸 S W} {L : Context 𝔸 El W} {X : Type u} [Nominal 𝔸 X]
  {c c' : Tree (knownSig 𝔸 S El W).R X}
  {K D B : Finset 𝔸} {h s hs g w w' : W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem base_safe (k : S.Kind) (v : S.Arg k)
    (hn : (M.withKnown El).step ⟨.inl k, v⟩ (h, Kn.some K) ≠ none) :
    M.step ⟨k, v⟩ h ≠ none := by
  intro e
  apply hn
  change (M.step ⟨k, v⟩ h).map _ = none
  rw [e]
  rfl

private theorem base_step (hW : NomSepAlg.W1 𝔸 W) (k : S.Kind) (v : S.Arg k)
    (κ : S.Ret k → Tree (knownSig 𝔸 S El W).R X)
    (ha : M.PersAct ⟨k, v⟩) (hn : M.step ⟨k, v⟩ h ≠ none) (hj : Join h g w)
    (st : (untracked M L).Step (Tree.node ⟨.inl k, v⟩ κ) w B c' w') (hd : Disjoint B K) :
    ∃ h', Join h' g w' ∧
      (M.withKnown El).Step (Tree.node ⟨.inl k, v⟩ κ) (h, Kn.some K) B c' (h', Kn.some K) := by
  obtain ⟨a, κ', O, b, he, ho, hm, hb, hav, hw, rfl⟩ := st
  cases Tree.node_act_inj he
  cases Tree.node_inj he
  have hdA : Disjoint B (supp (ActSig.Act.mk (S := S) k v)) := by
    obtain ⟨t, ht, hd'⟩ := hav
    have hd'' := hd'.mono_right (supp_subset (Tree.supports_node_act ht))
    rw [ActSig.supp_act] at hd'' ⊢
    exact hd''
  obtain ⟨h', hj'⟩ := ha.frame hn hj ho hm hb hdA hw
  obtain ⟨O', ho', hm'⟩ := ha.move hn hj ho hm hb hdA hw hj' (join_emp h) (join_emp h')
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right B)
  refine ⟨h', hj', ⟨.inl k, v⟩, κ, keepSet O' (Kn.some K), b, rfl, ?_,
    ⟨B, b, h', hm', by rwa [supp_kn_some], rfl⟩, ?_, hav, ?_, rfl⟩
  · change (M.step ⟨k, v⟩ h).map _ = _
    rw [ho']
    rfl
  · rw [supp_prod, hW _ _ _ hj'] at hb
    rw [supp_prod, supp_knownState]
    have hbg := hw.mono_right (show supp g ⊆ supp w by
      rw [hW _ _ _ hj]; exact Finset.subset_union_right)
    intro x hx
    have hy := hb hx
    have hz := Finset.disjoint_left.1 hbg hx
    simp only [Finset.mem_union] at hy ⊢
    tauto
  · rw [supp_knownState, Finset.disjoint_union_right]
    rw [hW _ _ _ hj] at hw
    exact ⟨hw.mono_right Finset.subset_union_left, hd⟩

variable [DecidableEq ι] {F : Finset ι} {z : W × Free ι}

theorem node_safe (hA : Acts (Allowed M L) c) (hn : ¬ (M.withKnown El).Faults c (h, Kn.some K))
    (hj : Join h g w) (a : (knownSig 𝔸 S El W).Act)
    (κ : (knownSig 𝔸 S El W).R a → Tree (knownSig 𝔸 S El W).R X)
    (hc : c = Tree.node a κ) : (shared M L).step a (w, Free.some F) ≠ none := by
  subst c
  have h0 := hA.node.1
  have h1 : (M.withKnown El).step a (h, Kn.some K) ≠ none :=
    fun e => hn ⟨_, _, a, κ, .refl _ _, rfl, e⟩
  refine lockMachine_step_ne_none fun hop => ?_
  rcases a with ⟨k | (i | i), v⟩
  · exact PersAct.safe h0 (base_safe k v h1) hj
  · cases hop
  · cases hop

/-- A certificate in the empty frame. The local binder A may differ from the shared binder B. -/
theorem project_step (hW : NomSepAlg.W1 𝔸 W)
    (hA : Acts (Allowed M L) c) (hn : ¬ (M.withKnown El).Faults c (h, Kn.some K))
    (hc : Supports (↑D : Set 𝔸) c) (hh : supp h ⊆ D) (hk : K ⊆ D)
    (hp : Disjoint (D \ K) (supp s))
    (inv : (s, Free.some F) ∈ LockInv (locks M L)) (hj : Join h s hs) (hw : Join hs g w)
    (st : (shared M L).Step c (w, Free.some F) B c' z) (hd : Disjoint B D) :
    ∃ h' s' hs' F' K' A, z.2 = Free.some F' ∧ (s', Free.some F') ∈ LockInv (locks M L) ∧
      Join h' s' hs' ∧ Join hs' g z.1 ∧
      (M.withKnown El).Step c (h, Kn.some K) A c' (h', Kn.some K') ∧
      K ⊆ K' ∧ K' ⊆ D ∪ supp s ∧ A ⊆ K' ∪ B ∧ supp s' ⊆ supp s ∪ K' := by
  obtain ⟨N, stN⟩ := st.stepN
  obtain ⟨a, κ, _, _, rfl, _⟩ := st
  have ha := hA.node.1
  have h0 : (M.withKnown El).step a (h, Kn.some K) ≠ none :=
    fun e => hn ⟨_, _, a, κ, .refl _ _, rfl, e⟩
  obtain ⟨_, ρ, γ, heq, hρ, hjρ⟩ := inv
  cases Free.some.inj heq
  rcases stN.lock_cases with ⟨i, b, hop, hi, hok, rfl, rfl, rfl⟩ |
    ⟨i, b, hop, hok, rfl, rfl, rfl⟩ | ⟨hop, w', rfl, st'⟩
  · rcases a with ⟨k | (j | j), v⟩ <;> cases hop
    change v = L.family i at ha
    change b = L.reply i at hok
    subst v b
    obtain ⟨r, ρ', hr, hρ', hsplit⟩ := hρ.erase hi
    obtain ⟨s', hrest, hrs⟩ := join_assoc hsplit hjρ
    obtain ⟨h', hhr, hj'⟩ := join_assoc' hj hrs
    have hsupp := hW r s' s hrs
    have sub : supp (𝔸 := 𝔸) r ⊆ supp s := by rw [hsupp]; exact Finset.subset_union_left
    have overlap : Disjoint (D \ (K ∪ supp (L.family i))) (supp r) :=
      hp.mono (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left) sub
    have loc := take_step M L i κ hc hh overlap hr hhr
    refine ⟨h', s', hs, _, _, _, rfl, ⟨_, ρ', γ, rfl, hρ', hrest⟩, hj', hw, loc,
      Finset.subset_union_left, Finset.union_subset_union hk sub, ?_, ?_⟩
    · exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
    · rw [hsupp]
      exact Finset.subset_union_right.trans Finset.subset_union_left
  · rcases a with ⟨k | (j | j), v⟩ <;> cases hop
    change v = L.family i at ha
    change b = L.reply i at hok
    subst v b
    obtain ⟨_, x, h', r, hhr, hr, _⟩ := orFault_ne_none (O := giveKSet (L.family i) h K) h0
    rw [L.single i x r hr] at hr
    obtain ⟨s', hrs, hj'⟩ := join_assoc hhr hj
    have inv' : (s', Free.some (insert i F)) ∈ LockInv (locks M L) := by
      by_cases hi : i ∈ F
      · obtain ⟨γ', _, hrest⟩ := join_swap hjρ hrs
        rw [Finset.insert_eq_of_mem hi]
        exact ⟨F, ρ, γ', rfl, hρ, hrest⟩
      · obtain ⟨ρ', hsplit, hrest⟩ := join_assoc' hrs hjρ
        exact ⟨_, ρ', γ, rfl, BigStar.cons hi hr hρ hsplit, hrest⟩
    have loc := give_step (K := K) M L i κ hc hr hhr
    rw [hW _ _ _ hhr] at hh
    refine ⟨h', s', hs, _, _, _, rfl, inv', hj', hw, loc, Finset.subset_union_left,
      (Finset.union_subset hk (Finset.subset_union_right.trans hh)).trans Finset.subset_union_left,
      Finset.empty_subset _, ?_⟩
    rw [hW _ _ _ hrs]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_right)
      Finset.subset_union_left
  · rcases a with ⟨k | (i | i), v⟩ <;> cases hop
    obtain ⟨fr, hfr, hw'⟩ := join_assoc hj hw
    obtain ⟨h', hj', loc⟩ :=
      base_step hW k v κ ha (base_safe k v h0) hw' st'.step (hd.mono_right hk)
    obtain ⟨hs', hh', hg'⟩ := join_assoc' hj' hfr
    exact ⟨h', s, hs', F, K, B, rfl, ⟨F, ρ, γ, rfl, hρ, hjρ⟩, hh', hg', loc,
      Finset.Subset.refl _, hk.trans Finset.subset_union_left, Finset.subset_union_right,
      Finset.subset_union_left⟩

end Silmaril.SSA.RetainedNames.Proofs
