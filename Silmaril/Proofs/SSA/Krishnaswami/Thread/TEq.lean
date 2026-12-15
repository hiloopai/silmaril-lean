module

public import Silmaril.SSA.Krishnaswami.Thread.TEq.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

variable {M sem}

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TEq.proof_symm (h : M.TEq sem Q Sp D c c' p) : M.TEq sem Q Sp D c' c p := by
  refine TEq.coind (fun Q Sp D c c' p => M.TEq sem Q Sp D c' c p) ?_ h
  intro Q Sp D c c' p h
  have hF := h.unfold
  exact ⟨hF.part, hF.safe', hF.safe, hF.seg.symm.mono subset_rfl fun G e e' h' he =>
    (EndRel.symm he).mono fun _ _ _ _ _ _ hr => Or.inl hr⟩

theorem TEq.proof_thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hs : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hκ : ∀ G, D ⊆ G → NodeRel sem (M.TEq sem) Q Sp G k v κ κ' p) :
    M.TEq sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  TEq.fold ⟨hp, hs, hs', by
    rw [Tree.cut_thr, Tree.cut_thr]
    exact RelNom.ret fun G hG => Or.inr ⟨_, _, k, v, κ, κ', rfl, rfl, Tree.fs_val hs.supports,
      Tree.fs_val hs'.supports, hκ G hG⟩⟩

omit [Infinite 𝔸] in
theorem proof_stopTree_supports (s : Set 𝔸) : Supports s (stopTree 𝔸 Fml S X) :=
  Tree.supports_node_const (fun _ _ => rfl) fun π _ => Tree.smul_bot π

theorem proof_teq_stop (hp : supp p ⊆ D) (hm : p ∈ Sp D) :
    M.TEq sem Q Sp D (stopTree 𝔸 Fml S X) (stopTree 𝔸 Fml S X) p :=
  TEq.proof_thr hp (safeD_stop (proof_stopTree_supports _) hm) (safeD_stop (proof_stopTree_supports _) hm)
    fun _ _ _ _ _ _ hg => hg.elim

theorem proof_teq_fork_stop (hW1 : NomSepAlg.W1 𝔸 W) {P : Fml} (hP : Precise sem P) (hsP : supp P ⊆ D)
    {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p) (hp : supp p ⊆ D) :
    M.TEq sem Q (fun _ => Set.univ) D
      (Tree.node (⟨.inr .fork, (P, P)⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => stopTree 𝔸 Fml S X)
      (Tree.node (⟨.inr .fork, (P, P)⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => stopTree 𝔸 Fml S X)
      p := by
  have hW : NomSepAlg.W1 𝔸 (Part 𝔸 W Fml) := part_W1 hW1
  have hact : Supports (↑D : Set 𝔸) (⟨.inr .fork, (P, P)⟩ : (thrSigF 𝔸 Fml S).Act) := fun π hπ => by
    have e : π • P = P := smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hsP ha))
    exact ActSig.Act.ext rfl (heq_of_eq (show ((π • P, π • P) : Fml × Fml) = (P, P) by rw [e]))
  have hsup : Supports (↑D : Set 𝔸)
      (Tree.node (⟨.inr .fork, (P, P)⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => stopTree 𝔸 Fml S X) :=
    Tree.supports_node_const hact (proof_stopTree_supports _)
  have hsafe : M.SafeD sem Q (fun _ => Set.univ) D
      (Tree.node (⟨.inr .fork, (P, P)⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => stopTree 𝔸 Fml S X) p :=
    safeD_fork hsup hP hpc hj fun a _ =>
      ⟨safeD_stop (proof_stopTree_supports _) hpc, fun pp' _ =>
        safeD_stop (proof_stopTree_supports _) (Set.mem_univ _)⟩
  refine TEq.proof_thr hp hsafe hsafe fun G hG r m G' p' hg => ?_
  obtain ⟨pc', pp', hpc', hj', a, -, rfl, h⟩ := hg
  have hsub : supp pc' ∪ supp pp' ⊆ G := by
    rw [← hW _ _ _ hj']
    exact hp.trans hG
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, hj''⟩
  · exact proof_teq_stop ((Finset.subset_union_left.trans hsub).trans (Finset.subset_insert _ _)) hpc'
  · refine proof_teq_stop ?_ (Set.mem_univ _)
    rw [hW _ _ _ hj'', supp_hdl]
    refine Finset.union_subset ((Finset.subset_union_right.trans hsub).trans
      (Finset.subset_insert _ _)) (Finset.insert_subset_insert _ (hsP.trans hG))

end Machine

end SSA
