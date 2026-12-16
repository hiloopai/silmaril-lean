module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeTrunc.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeTrunc.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeDRev.proof_trunc (k : ℕ) (hs : M.SafeDRev sem Q Sp D c p) :
    M.SafeDRev sem Q Sp D (Tree.trunc k c) p := by
  induction k generalizing Q Sp D c p with
  | zero => exact safeD_botRev Q Sp D p
  | succ k ih =>
    refine ⟨fun Q Sp D t p => M.SafeDRev sem Q Sp D t p ∨
      ∃ c, t = Tree.trunc (k + 1) c ∧ M.SafeDRev sem Q Sp D c p, Or.inr ⟨c, rfl, hs⟩, ?_⟩
    rintro Q Sp D t p (h | ⟨c, rfl, hs⟩)
    · exact h.unfold.mono fun _ _ _ _ _ h => Or.inl h
    · have hF := hs.unfold
      have hsup := Tree.supports_trunc (k + 1) hs.supports
      rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨kd, v, κ, rfl⟩ | ⟨kd, v, κ, rfl⟩
      · rw [Tree.trunc_bot]
        exact (safeD_botRev Q Sp D p).unfold.mono fun _ _ _ _ _ h => Or.inl h
      · rw [Tree.trunc_ret]
        exact hF.mono fun _ _ _ _ _ h => Or.inl h
      · rw [Tree.trunc_node] at hsup ⊢
        exact SafeDFRev.node_map hsup hF id (fun D' r p' _ h => Or.inr ⟨κ r, rfl, h⟩)
          fun D' r p' Qf _ h => Or.inr ⟨κ r, rfl, h⟩
      · rw [Tree.trunc_thr] at hsup ⊢
        exact SafeDFRev.node_map hsup hF id (fun D' r p' _ h => Or.inl (ih h))
          fun D' r p' Qf _ h => Or.inl (ih h)

theorem TEqRev.proof_truncF (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hSp : Monotone Sp) (k : ℕ) (h : M.TEqRev sem Q Sp D c c' p) :
    M.TEqFRev sem (TEqTruncRev M sem k) Q Sp D (Tree.trunc (k + 1) c) (Tree.trunc (k + 1) c') p := by
  have hF := h.unfold
  refine ⟨hF.part, hF.safe.proof_trunc _, hF.safe'.proof_trunc _, ?_⟩
  have hd : FunSupports (↑D : Set 𝔸) (fun e : Tree.End 𝔸 Fml S X =>
      (Tree.ret (Tree.truncEnd k e) : Tree S.R (Tree.End 𝔸 Fml S X))) := fun π _ e => by
    rw [Tree.smul_ret, Tree.smul_truncEnd]
  rw [Tree.cut_trunc hF.safe.supports, Tree.cut_trunc hF.safe'.supports]
  refine RelNom.bind hE hI hW (Tree.supports_cut hF.safe.supports)
    (Tree.supports_cut hF.safe'.supports) (supp_fst_sub hF.part) hd hd hF.seg ?_
  intro E _ D₂ q hD₂ hN hq hfit B N e h₁ q₁ B' e' ex ex' hee
  rcases hee with ⟨x, rfl, rfl⟩ | ⟨t, t', k₀, v, κ, κ', rfl, rfl, ht, ht', hn⟩
  · exact RelNom.ret fun G₂ _ => Or.inl ⟨x, rfl, rfl⟩
  · obtain ⟨st, hst⟩ := t.2
    obtain ⟨st', hst'⟩ := t'.2
    refine RelNom.ret fun G₂ hG₂ => Or.inr ⟨_, _, k₀, v, fun r => Tree.trunc k (κ r),
      fun r => Tree.trunc k (κ' r), rfl, rfl, ?_, ?_, fun r m G₂' p' hg => ?_⟩
    · rw [Tree.fs_val (Tree.supports_trunc (k + 1) hst), ht]
      exact Tree.trunc_thr k k₀ v κ
    · rw [Tree.fs_val (Tree.supports_trunc (k + 1) hst'), ht']
      exact Tree.trunc_thr k k₀ v κ'
    · obtain ⟨G', hG', hg'⟩ := hg.anti hG₂
      exact ⟨m.post_mono hQ, κ r, κ' r, (hn r m G' p' hg').weaken hG'
        (fun _ _ h => m.post_mono hQ h) (fun _ _ h => m.stop_mono sem hSp h), rfl, rfl⟩

theorem TEqRev.proof_le_trunc (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (k : ℕ) (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEqRev sem Q Sp D c c' p) :
    Pool.LeSRev M sem Sp D (Tree.trunc k c) (Tree.trunc k c') p := by
  induction k generalizing Q Sp D c c' p with
  | zero => exact Pool.LeSRev.refl (safeD_botRev _ Sp D p)
  | succ k ih =>
    refine (h.proof_truncF hE hI hW hQ hSp k).le hW hM hE hI hsem ?_ hSp
    rintro Q' Sp' D' a b p' hSp' ⟨hQ', c₁, c₁', h₁, rfl, rfl⟩
    exact ih hQ' hSp' h₁

end Machine

end SSA
