module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongNew.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongTwo.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem proof_only_localAct_of {𝒜 : S.Act → Prop} {a : S.Act} (ha : 𝒜 a) (h : M.LocalAct a) :
    (M.only 𝒜).LocalAct a where
  safe h0 hj := by
    rw [only_step_of ha] at h0 ⊢
    exact h.safe h0 hj
  frame h0 hj hO := by
    rw [only_step_of ha] at h0 hO
    exact h.frame h0 hj hO
  move h0 hj hO hmem hsub hda hdw hj' hj₂ hd := by
    rw [only_step_of ha] at h0 hO
    obtain ⟨w₂', O₂, h1, h2, h3⟩ := h.move h0 hj hO hmem hsub hda hdw hj' hj₂ hd
    exact ⟨w₂', O₂, h1, (only_step_of ha _).trans h2, h3⟩

variable {a a' : S.Act} {b : S.R a → S.Act} {k : (x : S.R a) → S.R (b x) → Tree S.R X}
  {k' : S.R a' → Tree S.R X} {s : Finset 𝔸} {h : W}

theorem proof_refNom_two_one (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hsa' : supp a' ⊆ s)
    (hh : supp h ⊆ s) (hk' : FunSupports (↑s : Set 𝔸) k')
    (H : ∀ g w B x w' h₁, Disjoint B s → Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' →
      Join h₁ g w' → ∃ x' w'' h₁', M.Step (Tree.op a') w B (Tree.ret x') w'' ∧ Join h₁' g w'' ∧
        (∀ g', Disjoint B (supp g') → (∃ v, Join h₁ g' v) → ∃ v, Join h₁' g' v) ∧
        ∀ g₁ w₁ B₂ y w₁' h₂, Join h₁ g₁ w₁ → M.Step (Tree.op (b x)) w₁ B₂ (Tree.ret y) w₁' →
          Join h₂ g₁ w₁' → B₂ = ∅ ∧ h₂ = h₁' ∧ k x y = k' x') :
    M.RefNom s (Tree.bind (Tree.op a) fun x => Tree.bind (Tree.op (b x)) (k x))
      (Tree.bind (Tree.op a') k') h := by
  refine refNom_of_show fun E _ D q hsD hN hq _ ob hs => ?_
  rcases AShow.of_op_bind hs with
    hid | ⟨N₀, q₀, w₀, w₀', B₁, x, h₁, ob₁, m₀, hj₀, hs₀, hj₀', hB₁, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · have hBs : Disjoint B₁ s := hB₁.mono_right (hsD.trans Finset.subset_union_left)
    obtain ⟨x', w'', h₁', hs', hj', hroom, hnext⟩ := H _ _ _ _ _ _ hBs hj₀ hs₀ hj₀'
    have kn : AKnown E D (Tree.op a' : Tree S.R (S.R a')) h q :=
      ⟨hN, (Tree.supports_op (supp_supports a')).mono (Finset.coe_subset.2 (hsa'.trans hsD)),
        hh.trans hsD, hq⟩
    have k₀ := m₀.known kn
    have kx := k₀.step hI hW hj₀ hs' hj'
    have hp := kx.part
    rcases AShow.of_op_bind hs₁ with
      hid | ⟨N₁, q₁, w₁, w₁', B₂, y, h₂, ob₂, m₁, hj₁, hst₁, hj₁', hB₂, hs₂, rfl⟩
    · -- the one step, and the environment goes on beside the part after it
      have hid' : E.Idle h₁' (D ∪ N₀ ∪ B₁) q₀ ob₁ :=
        hid.part_apart hroom (hp.trans Finset.subset_union_left) k₀.env k₀.state hB₁
          Finset.subset_union_right
      exact ⟨_, AShow.op_bind hk' m₀ hj₀ hs' hj' hB₁ hBs (hid'.show _), rfl⟩
    · obtain ⟨hB₂', hh₂, hkk⟩ := hnext _ _ _ _ _ _ hj₁ hst₁ hj₁'
      subst hB₂' hh₂
      have hd₁ := m₁.disjoint
      have m₁' : E.Moves h₂ (D ∪ N₀ ∪ B₁) q₀ N₁ q₁ :=
        m₁.part_apart hroom k₀.env k₀.state (by fin_names)
          (Finset.disjoint_left.2 fun n hn hn' => by
            have := hp hn'
            fin_names)
      rw [Finset.union_empty, hkk] at hs₂
      exact ⟨_, AShow.op_bind hk' m₀ hj₀ hs' hj' hB₁ hBs (m₁'.show hs₂), rfl⟩

theorem proof_refNom_one_two
    (hK : FunSupports (↑s : Set 𝔸) fun x => Tree.bind (Tree.op (b x)) (k x))
    (hk : ∀ x, ∃ sd : Finset 𝔸, FunSupports (↑sd : Set 𝔸) (k x))
    (H : ∀ g w B x' w'' h₁', Disjoint B s → Join h g w →
      M.Step (Tree.op a') w B (Tree.ret x') w'' → Join h₁' g w'' →
        ∃ x w' h₁ y, M.Step (Tree.op a) w B (Tree.ret x) w' ∧ Join h₁ g w' ∧
          M.Step (Tree.op (b x)) w' ∅ (Tree.ret y) w'' ∧ k x y = k' x') :
    M.RefNom s (Tree.bind (Tree.op a') k')
      (Tree.bind (Tree.op a) fun x => Tree.bind (Tree.op (b x)) (k x)) h := by
  refine refNom_of_show fun E _ D q hsD hN hq _ ob hs => ?_
  rcases AShow.of_op_bind hs with
    hid | ⟨N₀, q₀, w₀, w₀', B₁, x', h₁', ob', m₀, hj₀, hs₀, hj₀', hB₁, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · have hBs : Disjoint B₁ s := hB₁.mono_right (hsD.trans Finset.subset_union_left)
    obtain ⟨x, w', h₁, y, hsa, hj₁, hsb, hkk⟩ := H _ _ _ _ _ _ hBs hj₀ hs₀ hj₀'
    obtain ⟨sd, hsd⟩ := hk x
    rw [← hkk, ← Finset.union_empty (D ∪ N₀ ∪ B₁), ← Finset.union_empty (D ∪ N₀ ∪ B₁ ∪ ∅)]
      at hs₁
    have s₂ := AShow.op_bind hsd (Env.Moves.refl _ _) hj₁ hsb hj₀'
      (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) hs₁
    rw [AOb.pre_empty] at s₂
    exact ⟨_, AShow.op_bind hK m₀ hj₀ hsa hj₁ hB₁ hBs s₂, rfl⟩

theorem proof_refNom_op_stay {a : S.Act} {k : S.R a → Tree S.R X} {c' : Tree S.R X}
    (hsa : supp a ⊆ s) (hh : supp h ⊆ s)
    (H : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
      B = ∅ ∧ h' = h ∧ M.RefNom s (k x) c' h) :
    M.RefNom s (Tree.bind (Tree.op a) k) c' h := by
  refine refNom_of_show fun E _ D q hsD hN hq hf ob hs => ?_
  rcases AShow.of_op_bind hs with
    hid | ⟨N₀, q₀, w₀, w₀', B₁, x, h₁, ob', m₀, hj₀, hs₀, hj₀', hB₁, hs₁, rfl⟩
  · exact ⟨ob, hid.show _, rfl⟩
  · obtain ⟨hB, hh₁, href⟩ := H _ _ _ _ _ _ hj₀ hs₀ hj₀'
    subst hB hh₁
    have kn : AKnown E D (Tree.op a : Tree S.R (S.R a)) h₁ q :=
      ⟨hN, (Tree.supports_op (supp_supports a)).mono (Finset.coe_subset.2 (hsa.trans hsD)),
        hh.trans hsD, hq⟩
    have k₀ := m₀.known kn
    rw [Finset.union_empty] at hs₁
    obtain ⟨ob'', hs'', he⟩ := href.show (hsD.trans Finset.subset_union_left) k₀.env k₀.state
      (m₀.fits hf) hs₁
    exact ⟨_, m₀.show hs'', AOb.out_pre_empty he N₀⟩

end Machine

end SSA
