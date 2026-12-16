module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongNew.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem proof_refNom_op_map {a a' : S.Act} {φ : S.R a → X} {φ' : S.R a' → X} {s : Finset 𝔸} {h : W}
    (hφ' : FunSupports (↑s : Set 𝔸) (fun x' : S.R a' => (Tree.ret (φ' x') : Tree S.R X)))
    (H : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
      ∃ x', M.Step (Tree.op a') w B (Tree.ret x') w' ∧ φ' x' = φ x) :
    M.RefNom s (Tree.bind (Tree.op a) fun x => (Tree.ret (φ x) : Tree S.R X))
      (Tree.bind (Tree.op a') fun x' => Tree.ret (φ' x')) h := by
  refine refNom_of_show fun E _ D q hsD hN hq _ ob hs => ?_
  rcases AShow.of_op_bind hs with
    hid | ⟨N₀, q₀, w₀, w₀', B₁, x, h₁, ob', m₀, hj₀, hs₀, hj₀', hB₁, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · obtain ⟨x', hs', hx'⟩ := H _ _ _ _ _ _ hj₀ hs₀ hj₀'
    have hs₁' : M.AShow E (D ∪ N₀ ∪ B₁) (Tree.ret (φ' x') : Tree S.R X) h₁ q₀ ob' := by
      rw [hx']
      exact hs₁
    exact ⟨_, AShow.op_bind hφ' m₀ hj₀ hs' hj₀' hB₁
      (hB₁.mono_right (hsD.trans Finset.subset_union_left)) hs₁', rfl⟩

end General

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

theorem proof_agreeNom_new_inhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {ι : 𝔸 → El s}
    (hι : ∀ (π : FinPerm 𝔸) l, π • ι l = ι (π • l))
    (hsurj : Function.Surjective ι) {𝓔 : Fam 𝔸 (El s) W}
    (h𝓔 : ∀ a, 𝓔.sat a = {(SepAlg.emp : W)}) (n : Finset 𝔸) (h : W) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun l => Tree.ret (ι l)) (inhaleT S₀ s 𝓔) h := by
  have hse : supp (𝔸 := 𝔸) (SepAlg.emp : W) = ∅ :=
    Finset.subset_empty.1 (supp_subset fun π _ => NomSepAlg.smul_emp (𝔸 := 𝔸) π)
  have hsE : supp (𝔸 := 𝔸) 𝓔 = ∅ := Finset.subset_empty.1 (supp_subset fun π _ => by
    ext a : 2
    rw [Fam.smul_sat, h𝓔, h𝓔, Set.smul_set_singleton, NomSepAlg.smul_emp])
  -- the names of `ι l` are among `{l}`
  have hsub : ∀ l, supp (𝔸 := 𝔸) (ι l) ⊆ {l} := fun l => supp_subset fun π hπ => by
    rw [hι, show π • l = l from hπ l (by simp)]
  by_cases hsupp : ∀ l, supp (𝔸 := 𝔸) (ι l) = {l}
  swap
  · -- no `ι l` has a name: the sort has one element, and each side agrees with `ret` of it
    obtain ⟨l₀, hl₀⟩ := not_forall.1 hsupp
    have h0 : supp (𝔸 := 𝔸) (ι l₀) = ∅ := by
      rcases Finset.subset_singleton_iff.1 (hsub l₀) with h1 | h1
      · exact h1
      · exact (hl₀ h1).elim
    have hconst : ∀ l, ι l = ι l₀ := fun l => by
      have h1 := hι (FinPerm.swap l₀ l) l₀
      rw [show FinPerm.swap l₀ l • l₀ = l from FinPerm.swap_apply_left l₀ l] at h1
      rw [← h1]
      exact smul_eq_of_fixes_supp fun a ha => by
        rw [h0] at ha
        exact (Finset.notMem_empty a ha).elim
    have hone : ∀ a : El s, a = ι l₀ := fun a => by
      obtain ⟨l, rfl⟩ := hsurj a
      exact hconst l
    have eB0 : supp (𝔸 := 𝔸) (ι l₀, (SepAlg.emp : W)) \ supp 𝓔 = ∅ := by
      rw [supp_prod, h0, hse, hsE, Finset.union_empty, Finset.sdiff_empty]
    have hset : ∀ w : W, inhaleSet (A := El s) 𝓔 w = {Res.mk ∅ (ι l₀, w)} := fun w => by
      ext o
      constructor
      · rintro ⟨a, p, wp, hp, hj, -, rfl⟩
        rw [h𝓔] at hp
        obtain rfl : p = SepAlg.emp := hp
        obtain rfl := join_func hj (join_emp w)
        obtain rfl := hone a
        rw [eB0]
        exact Set.mem_singleton _
      · rintro rfl
        exact ⟨ι l₀, SepAlg.emp, w, by rw [h𝓔]; rfl, join_emp w, by
          rw [eB0]
          exact Finset.disjoint_empty_left _, by rw [eB0]⟩
    have e1 : (Tree.bind (newT 𝔸 S₀ El W) fun l => Tree.ret (ι l)) =
        Tree.bind (newT 𝔸 S₀ El W) fun _ =>
          (Tree.ret (ι l₀) : Tree (ghostSig 𝔸 S₀ El W).R (El s)) := by
      congr 1
      funext l
      rw [hconst l]
    rw [e1]
    refine AgreeNom.trans (agreeNom_op_discard (M := M₀.withGhostT El) hW1 (a := newA 𝔸 S₀ El W)
      (by rw [h0]; exact Finset.empty_subset _) fun _ w _ =>
        ⟨newSet w, withGhostT_step_new w, newSet_nonempty w,
          fun _ _ _ hmem hsub hdw => (newSet_mk hmem hsub hdw).1⟩) (AgreeNom.symm ?_)
    exact (agreeAlong_op_ret (a := inhA S₀ s 𝓔) (b := ι l₀) fun g w _ => by
      rw [withGhostT_step_inhale, hset w]
      rfl).agreeNom n
  have eB : ∀ l, supp (𝔸 := 𝔸) (ι l, (SepAlg.emp : W)) \ supp 𝓔 = {l} := fun l => by
    rw [supp_prod, hsupp, hse, hsE, Finset.union_empty, Finset.sdiff_empty]
  -- the two steps, at a name that is new
  have hnew : ∀ (w : W) (l : 𝔸), l ∉ supp w →
      (M₀.withGhostT El).Step (Tree.op (newA 𝔸 S₀ El W)) w {l} (Tree.ret l) w := fun w l hl =>
    step_op_iff.2 ⟨newSet w, l, withGhostT_step_new w, ⟨l, hl, rfl⟩,
      singleton_subset_supp_pair l w, by rw [supp_newA]; exact Finset.disjoint_empty_right _,
      Finset.disjoint_singleton_left.2 hl, rfl⟩
  have hmemE : ∀ (w : W) (l : 𝔸), l ∉ supp w →
      Res.mk {l} (ι l, w) ∈ inhaleSet (A := El s) 𝓔 w := fun w l hl =>
    ⟨ι l, SepAlg.emp, w, by rw [h𝓔]; rfl, join_emp w, by
      rw [eB]
      exact Finset.disjoint_singleton_left.2 hl, by rw [eB]⟩
  have hsubl : ∀ (w : W) (l : 𝔸), ({l} : Finset 𝔸) ⊆ supp (𝔸 := 𝔸) (ι l, w) := fun w l => by
    rw [supp_prod, hsupp]
    exact Finset.subset_union_left
  have hdE : ∀ l : 𝔸, Disjoint ({l} : Finset 𝔸) (supp (𝔸 := 𝔸) (inhA S₀ s 𝓔)) := fun l => by
    have e : supp (𝔸 := 𝔸) (inhA S₀ s 𝓔) = supp 𝓔 := ActSig.supp_act _
    rw [e, hsE]
    exact Finset.disjoint_empty_right _
  have hinh : ∀ (w : W) (l : 𝔸), l ∉ supp w →
      (M₀.withGhostT El).Step (Tree.op (inhA S₀ s 𝓔)) w {l} (Tree.ret (ι l)) w := fun w l hl =>
    step_op_iff.2 ⟨inhaleSet 𝓔 w, ι l, withGhostT_step_inhale 𝓔 w, hmemE w l hl, hsubl w l,
      hdE l, Finset.disjoint_singleton_left.2 hl, rfl⟩
  have hφι : FunSupports (↑n : Set 𝔸)
      (fun l : 𝔸 => (Tree.ret (ι l) : Tree (ghostSig 𝔸 S₀ El W).R (El s))) :=
    fun π _ l => by rw [Tree.smul_ret, hι]
  rw [← Tree.bind_ret (inhaleT S₀ s 𝓔)]
  refine agreeNom_iff.2 ⟨?_, ?_⟩
  · refine proof_refNom_op_map (X := El s) (a := newA 𝔸 S₀ El W) (a' := inhA S₀ s 𝓔) (φ := ι)
      (φ' := id) (fun π _ x' => Tree.smul_ret π x') ?_
    intro g w B (l : 𝔸) w' h' hj hs hj'
    obtain ⟨O, l', hstep, hmem, hsub, -, hdw, hl⟩ := step_op_iff.1 hs
    obtain rfl := Tree.ret_inj hl
    rw [withGhostT_step_new] at hstep
    obtain rfl := Option.some.inj hstep
    obtain ⟨hw, hB, hlw⟩ := newSet_mk (𝔸 := 𝔸) hmem hsub hdw
    subst hw hB
    exact ⟨ι l, hinh w' l hlw, rfl⟩
  · refine proof_refNom_op_map (X := El s) (a := inhA S₀ s 𝓔) (a' := newA 𝔸 S₀ El W) (φ := id)
      (φ' := ι) hφι ?_
    intro g w B (a : El s) w' h' hj hs hj'
    obtain ⟨O, a', hstep, hmem, hsub, hda, hdw, ha⟩ := step_op_iff.1 hs
    obtain rfl := Tree.ret_inj ha
    rw [withGhostT_step_inhale] at hstep
    obtain rfl := Option.some.inj hstep
    rw [ActSig.supp_act] at hda
    obtain ⟨p, hp, hjp, hB⟩ := inhaleSet_mk (A := El s) hW1 hmem hsub
      (Finset.disjoint_union_right.2 ⟨hdw, hda⟩)
    rw [h𝓔] at hp
    obtain rfl : p = SepAlg.emp := hp
    have hw := join_func hjp (join_emp w)
    subst w'
    obtain ⟨l, rfl⟩ := hsurj a
    rw [eB] at hB
    subst hB
    exact ⟨l, hnew w l (Finset.disjoint_singleton_left.1 hdw), rfl⟩

end Ghost

end Machine

end SSA
