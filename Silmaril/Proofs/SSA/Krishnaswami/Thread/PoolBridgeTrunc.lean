module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeTrunc.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeTrunc.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem proof_trunc_node (k : ℕ) (kd : S.Kind) (v : S.Arg kd)
    (κ : S.Ret kd → Tree (thrSigF 𝔸 Fml S).R X) :
    trunc (k + 1) (node (⟨.inl kd, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inl kd, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => trunc (k + 1) (κ r) := by
  have e : truncStep (trunc k) (node (⟨.inl kd, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inl kd, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => ret (.inr (κ r)) :=
    truncStep_node (trunc k) (⟨.inl kd, v⟩ : (thrSigF 𝔸 Fml S).Act) κ
  rw [trunc_succ, e, bind_node]
  refine congrArg _ (funext fun r => ?_)
  rw [ret_bind]
  rfl

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem proof_trunc_thr (k : ℕ) (kd : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml kd)
    (κ : ThrKind.Ret 𝔸 kd → Tree (thrSigF 𝔸 Fml S).R X) :
    trunc (k + 1) (node (⟨.inr kd, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inr kd, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r => trunc k (κ r) := by
  have e : truncStep (trunc k) (node (⟨.inr kd, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      node (⟨.inr kd, v⟩ : (thrSigF 𝔸 Fml S).Act) fun r =>
        bind (trunc k (κ r)) fun x => ret (.inl x) :=
    truncStep_node (trunc k) (⟨.inr kd, v⟩ : (thrSigF 𝔸 Fml S).Act) κ
  rw [trunc_succ, e, bind_node]
  refine congrArg _ (funext fun r => ?_)
  rw [bind_assoc]
  refine Eq.trans (congrArg _ (funext fun x => ?_)) (bind_ret _)
  rw [ret_bind]
  rfl

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem proof_trunc_thrF (k : ℕ) (c : Tree S.R X) :
    trunc (k + 1) (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = thrF c := by
  refine eq_of_bisim (fun u u' => ∃ c : Tree S.R X,
    u = trunc (k + 1) (thrF c : Tree (thrSigF 𝔸 Fml S).R X) ∧ u' = thrF c) ?_ ⟨c, rfl, rfl⟩
  rintro _ _ ⟨c, rfl, rfl⟩
  rcases c.cases with rfl | ⟨x, rfl⟩ | ⟨⟨kd, v⟩, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [thrF_bot, trunc_bot], thrF_bot⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, by rw [thrF_ret, trunc_ret], thrF_ret x⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨⟨.inl kd, v⟩, fun r => trunc (k + 1) (thrF (κ r)),
      fun r => thrF (κ r), ?_, thrF_node_mk kd v κ, fun r => ⟨κ r, rfl, rfl⟩⟩))
    exact (congrArg (trunc (k + 1)) (thrF_node_mk kd v κ)).trans (proof_trunc_node k kd v _)

theorem proof_smul_trunc (π : FinPerm 𝔸) (k : ℕ) (c : Tree (thrSigF 𝔸 Fml S).R X) :
    π • trunc k c = trunc k (π • c) := by
  induction k generalizing c with
  | zero => exact smul_bot π
  | succ k ih =>
    refine eq_of_bisim (fun u u' => ∃ c : Tree (thrSigF 𝔸 Fml S).R X,
      u = π • trunc (k + 1) c ∧ u' = trunc (k + 1) (π • c)) ?_ ⟨c, rfl, rfl⟩
    rintro _ _ ⟨c, rfl, rfl⟩
    rcases thr_cases c with rfl | ⟨x, rfl⟩ | ⟨kd, v, κ, rfl⟩ | ⟨kd, v, κ, rfl⟩
    · exact Or.inr (Or.inl ⟨by rw [trunc_bot, smul_bot], by rw [smul_bot, trunc_bot]⟩)
    · left
      rw [trunc_ret, smul_ret, trunc_ret]
    · refine Or.inr (Or.inr (Or.inr ⟨⟨.inl kd, π • v⟩, fun r => π • trunc (k + 1) (κ (π⁻¹ • r)),
        fun r => trunc (k + 1) (π • κ (π⁻¹ • r)), ?_, ?_, fun r => ⟨κ (π⁻¹ • r), rfl, rfl⟩⟩))
      · rw [proof_trunc_node]
        exact smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inl kd) v fun r => trunc (k + 1) (κ r)
      · exact (congrArg (trunc (k + 1)) (smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inl kd) v κ)).trans
          (proof_trunc_node k kd (π • v) _)
    · left
      rw [proof_trunc_thr]
      refine (smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr kd) v fun r => trunc k (κ r)).trans ?_
      refine Eq.trans ?_ ((congrArg (trunc (k + 1))
        (smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr kd) v κ)).trans
          (proof_trunc_thr k kd (π • v) _)).symm
      exact congrArg _ (funext fun r => ih _)

theorem proof_supports_trunc {s : Set 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} (k : ℕ)
    (h : Supports s c) : Supports s (trunc k c) := fun π hπ => by rw [proof_smul_trunc, h π hπ]

theorem proof_smul_truncEnd (π : FinPerm 𝔸) (k : ℕ) (e : End 𝔸 Fml S X) :
    π • truncEnd k e = truncEnd k (π • e) := by
  cases e with
  | inl x => rfl
  | inr t =>
    show Sum.inr (π • Tree.fs 𝔸 (trunc (k + 1) t.1)) = Sum.inr (Tree.fs 𝔸 (trunc (k + 1) (π • t.1)))
    rw [Tree.smul_fs, proof_smul_trunc]

theorem proof_cut_trunc [Infinite 𝔸] {c : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸}
    (hc : Supports (↑s : Set 𝔸) c) (k : ℕ) :
    cut (trunc (k + 1) c) = bind (cut c) fun e => ret (truncEnd k e) := by
  refine eq_of_bisim (fun u u' => ∃ (c : Tree (thrSigF 𝔸 Fml S).R X) (s : Finset 𝔸),
    Supports (↑s : Set 𝔸) c ∧ u = cut (trunc (k + 1) c) ∧
      u' = bind (cut c) fun e => ret (truncEnd k e)) ?_ ⟨c, s, hc, rfl, rfl⟩
  rintro _ _ ⟨c, s, hc, rfl, rfl⟩
  rcases thr_cases c with rfl | ⟨x, rfl⟩ | ⟨kd, v, κ, rfl⟩ | ⟨kd, v, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [trunc_bot, cut_bot], by rw [cut_bot, bot_bind]⟩)
  · left
    rw [trunc_ret, cut_ret, ret_bind]
    rfl
  · refine Or.inr (Or.inr (Or.inr ⟨⟨kd, v⟩, fun r => cut (trunc (k + 1) (κ r)),
      fun r => bind (cut (κ r)) fun e => ret (truncEnd k e), ?_, ?_,
      fun r => ⟨κ r, s ∪ supp r, ?_, rfl, rfl⟩⟩))
    · exact (congrArg cut (proof_trunc_node k kd v κ)).trans (cut_node kd v _)
    · rw [cut_node, bind_node]
    · have hr : Supports (↑(s ∪ supp r) : Set 𝔸) r :=
        supports_mono Finset.subset_union_right (supp_supports r)
      exact supports_sub_of_supports (S := thrSigF 𝔸 Fml S) (k := .inl kd) (κ := κ) hc
        Finset.subset_union_left (r := r) hr
  · left
    rw [cut_thr, ret_bind]
    show _ = ret (Sum.inr (Tree.fs 𝔸 (trunc (k + 1) (Tree.fs 𝔸 _).1)))
    rw [Tree.fs_val hc, proof_trunc_thr]
    exact cut_thr kd v _

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem SafeD.proof_trunc (k : ℕ) (hs : M.SafeD sem Q Sp D c p) :
    M.SafeD sem Q Sp D (Tree.trunc k c) p := by
  induction k generalizing Q Sp D c p with
  | zero => exact safeD_bot Q Sp D p
  | succ k ih =>
    refine ⟨fun Q Sp D t p => M.SafeD sem Q Sp D t p ∨
      ∃ c, t = Tree.trunc (k + 1) c ∧ M.SafeD sem Q Sp D c p, Or.inr ⟨c, rfl, hs⟩, ?_⟩
    rintro Q Sp D t p (h | ⟨c, rfl, hs⟩)
    · exact h.unfold.mono fun _ _ _ _ _ h => Or.inl h
    · have hF := hs.unfold
      have hsup := Tree.proof_supports_trunc (k + 1) hs.supports
      rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨kd, v, κ, rfl⟩ | ⟨kd, v, κ, rfl⟩
      · rw [Tree.trunc_bot]
        exact (safeD_bot Q Sp D p).unfold.mono fun _ _ _ _ _ h => Or.inl h
      · rw [Tree.trunc_ret]
        exact hF.mono fun _ _ _ _ _ h => Or.inl h
      · rw [Tree.proof_trunc_node] at hsup ⊢
        exact SafeDF.node_map hsup hF id (fun D' r p' _ h => Or.inr ⟨κ r, rfl, h⟩)
          fun D' r p' Qf _ h => Or.inr ⟨κ r, rfl, h⟩
      · rw [Tree.proof_trunc_thr] at hsup ⊢
        exact SafeDF.node_map hsup hF id (fun D' r p' _ h => Or.inl (ih h))
          fun D' r p' Qf _ h => Or.inl (ih h)

theorem TEq.proof_truncF (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hSp : Monotone Sp) (k : ℕ) (h : M.TEq sem Q Sp D c c' p) :
    M.TEqF sem (TEqTrunc M sem k) Q Sp D (Tree.trunc (k + 1) c) (Tree.trunc (k + 1) c') p := by
  have hF := h.unfold
  refine ⟨hF.part, hF.safe.proof_trunc _, hF.safe'.proof_trunc _, ?_⟩
  have hd : FunSupports (↑D : Set 𝔸) (fun e : Tree.End 𝔸 Fml S X =>
      (Tree.ret (Tree.truncEnd k e) : Tree S.R (Tree.End 𝔸 Fml S X))) := fun π _ e => by
    rw [Tree.smul_ret, Tree.proof_smul_truncEnd]
  rw [Tree.proof_cut_trunc hF.safe.supports, Tree.proof_cut_trunc hF.safe'.supports]
  refine RelNom.bind hE hI hW (Tree.supports_cut hF.safe.supports)
    (Tree.supports_cut hF.safe'.supports) (supp_fst_sub hF.part) hd hd hF.seg ?_
  intro E _ D₂ q hD₂ hN hq hfit B N e h₁ q₁ B' e' ex ex' hee
  rcases hee with ⟨x, rfl, rfl⟩ | ⟨t, t', k₀, v, κ, κ', rfl, rfl, ht, ht', hn⟩
  · exact RelNom.ret fun G₂ _ => Or.inl ⟨x, rfl, rfl⟩
  · obtain ⟨st, hst⟩ := t.2
    obtain ⟨st', hst'⟩ := t'.2
    refine RelNom.ret fun G₂ hG₂ => Or.inr ⟨_, _, k₀, v, fun r => Tree.trunc k (κ r),
      fun r => Tree.trunc k (κ' r), rfl, rfl, ?_, ?_, fun r m G₂' p' hg => ?_⟩
    · rw [Tree.fs_val (Tree.proof_supports_trunc (k + 1) hst), ht]
      exact Tree.proof_trunc_thr k k₀ v κ
    · rw [Tree.fs_val (Tree.proof_supports_trunc (k + 1) hst'), ht']
      exact Tree.proof_trunc_thr k k₀ v κ'
    · obtain ⟨G', hG', hg'⟩ := hg.anti hG₂
      exact ⟨m.post_mono hQ, κ r, κ' r, (hn r m G' p' hg').weaken hG'
        (fun _ _ h => m.post_mono hQ h) (fun _ _ h => m.stop_mono sem hSp h), rfl, rfl⟩

theorem TEq.proof_le_trunc (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (k : ℕ) (hQ : Monotone Q) (hSp : Monotone Sp) (h : M.TEq sem Q Sp D c c' p) :
    Pool.LeS M sem Sp D (Tree.trunc k c) (Tree.trunc k c') p := by
  induction k generalizing Q Sp D c c' p with
  | zero => exact Pool.LeS.refl (safeD_bot _ Sp D p)
  | succ k ih =>
    refine (h.proof_truncF hE hI hW hQ hSp k).le hW hM hE hI hsem ?_ hSp
    rintro Q' Sp' D' a b p' hSp' ⟨hQ', c₁, c₁', h₁, rfl, rfl⟩
    exact ih hQ' hSp' h₁

end Machine

end SSA
