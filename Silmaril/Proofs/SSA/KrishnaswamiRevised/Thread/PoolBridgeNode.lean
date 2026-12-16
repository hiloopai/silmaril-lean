module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeNode.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {G : Finset 𝔸}
  {p : Part 𝔸 W Fml}

theorem proof_safeD_op_givesRev {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {k : ThrKind.{u}}
    {v : ThrKind.ArgF 𝔸 Fml k} {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hk : k ≠ .fork)
    (hs : M.SafeDRev sem Q Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p) :
    M.SafeDRev sem (givesPost sem G p k v) Sp G
      (Tree.op (R := (thrSigF 𝔸 Fml S).R) (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) p := by
  have hsup : Supports (↑G : Set 𝔸)
      (Tree.op (R := (thrSigF 𝔸 Fml S).R) (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act)) :=
    Tree.supports_op (Tree.supports_node_act hs.supports)
  have hF := hs.unfold
  have hu : ∀ D' : Finset 𝔸, Supports (↑D' : Set 𝔸)
      (Tree.ret PUnit.unit : Tree (thrSigF 𝔸 Fml S).R PUnit.{u + 1}) :=
    fun D' => Tree.supports_ret_iff.2 fun _ _ => rfl
  cases k with
  | fork => exact (hk rfl).elim
  | stop => exact Machine.safeD_stopRev hsup (hF.stop κ rfl)
  | join =>
    obtain ⟨Qf, p₀, hj, -⟩ := hF.join v κ rfl
    exact Machine.safeD_joinRev hsup hj fun pq hpq p' hj' =>
      Machine.safeD_retRev (hu _) ⟨_, subset_rfl, ⟨Qf, p₀, pq, hj, hpq, hj', rfl, rfl⟩⟩
  | detach =>
    obtain ⟨Qf, p₀, hj, he, -⟩ := hF.detach v κ rfl
    exact Machine.safeD_detachRev hsup hj he
      (Machine.safeD_retRev (hu _) ⟨_, subset_rfl, ⟨Qf, hj, he, rfl, rfl⟩⟩)
  | newlock =>
    obtain ⟨hP, pR, p₀, hpR, hj, -⟩ := hF.newlock v κ rfl
    exact Machine.safeD_newlockRev hsup hP hpR hj fun ℓ hℓ p' hj' =>
      Machine.safeD_retRev
        (Tree.supports_ret_iff.2 fun π hπ => hπ ℓ (by simp))
        ⟨_, subset_rfl, ⟨pR, p₀, hpR, hj, hℓ, hj', rfl, rfl⟩⟩
  | acquire =>
    obtain ⟨cl, p₀, hcl, hj, -⟩ := hF.acquire v κ rfl
    exact Machine.safeD_acquireRev hsup hcl hj fun pR hpR p₁ p' hj₁ hj₂ =>
      Machine.safeD_retRev (hu _)
        ⟨_, subset_rfl, ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hj₁, hj₂, rfl, rfl⟩⟩
  | release =>
    obtain ⟨cl, p₀, pR, p₁, hcl, hpr, hj, hpR, hjR, -⟩ := hF.release v κ rfl
    exact Machine.safeD_releaseRev hsup hcl hpr hj hpR hjR fun p' hj' =>
      Machine.safeD_retRev (hu _)
        ⟨_, subset_rfl, ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hjR, hj', rfl, rfl⟩⟩
  | destroy =>
    obtain ⟨Rf, p₀, hj, -⟩ := hF.destroy v κ rfl
    exact Machine.safeD_destroyRev hsup hj fun pR hpR p' hj' =>
      Machine.safeD_retRev (hu _) ⟨_, subset_rfl, ⟨Rf, p₀, pR, hj, hpR, hj', rfl, rfl⟩⟩

theorem LeSRev.proof_thr (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp G
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp G
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hle : ∀ (r : ThrKind.Ret 𝔸 k) (m : EndMode Fml) (G' : Finset 𝔸) (p' : Part 𝔸 W Fml),
      Gives sem G p k v r m G' p' → LeSRev M sem (m.stop sem Sp) G' (κ r) (κ' r) p') :
    LeSRev M sem Sp G (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p := by
  by_cases hk : k = .fork
  · subst hk
    obtain ⟨P, Qf⟩ : Fml × Fml := v
    exact LeSRev.fork hW hM hE hI hsem hs hs'
      (fun a ha pc pp hpc hj => hle (Sum.inr PUnit.unit) (.child Qf) (insert a G) pc
        ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)
      (fun a ha pc pp pp' hpc hj hj' => hle (Sum.inl a) .main (insert a G) pp'
        ⟨pc, pp, hpc, hj, a, ha, rfl, Or.inr ⟨rfl, rfl, hj'⟩⟩)
  · exact LeSRev.node hW hM hE hI hsem (a := (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act))
      (Q := givesPost sem G p k v) givesPost_mono hSpm
      (sd := G) (fun π hπ r => Tree.smul_sub_of_supports hs.supports hπ r)
      (fun π hπ r => Tree.smul_sub_of_supports hs'.supports hπ r) subset_rfl
      (proof_safeD_op_givesRev hk hs)
      (fun D' r p' _ _ ⟨G', hG', hg⟩ => (hle r .main G' p' hg).mono hSpm hG')

end Pool

end SSA
