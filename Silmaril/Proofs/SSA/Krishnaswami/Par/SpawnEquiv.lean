module

public import Silmaril.SSA.Krishnaswami.Par.SpawnEquiv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SpawnEquiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] instNominalPUnit

namespace Sched

omit [Infinite 𝔸] in
theorem proof_smul_lift (π : FinPerm 𝔸) (c : Tree S.R X) :
    π • (lift 𝔸 c : Tree S.R (X × Th 𝔸 S)) = lift 𝔸 (π • c) := by
  unfold lift
  rw [Tree.smul_bind]
  congr 1
  funext x
  rw [Tree.smul_ret]
  show Tree.ret (π • π⁻¹ • x, π • Tree.fs 𝔸 (Tree.ret PUnit.unit)) = _
  rw [Tree.smul_fs, Tree.smul_ret, smul_inv_smul]

omit [Infinite 𝔸] in
theorem proof_smul_spawnR (π : FinPerm 𝔸) (t : Tree S.R PUnit.{u + 1}) :
    π • (spawnR 𝔸 t : Tree S.R (PUnit.{u + 1} × Th 𝔸 S)) = spawnR 𝔸 (π • t) := by
  unfold spawnR
  rw [Tree.smul_ret]
  show Tree.ret (π • PUnit.unit, π • Tree.fs 𝔸 t) = _
  rw [Tree.smul_fs]

omit [Infinite 𝔸] in
theorem proof_smul_close (π : FinPerm 𝔸) (c : Tree S.R (X × Th 𝔸 S)) :
    π • (close c : Tree S.R X) = close (π • c) := by
  have hd : ∀ (π : FinPerm 𝔸) (p : X × Th 𝔸 S),
      π • (Tree.bind p.2.1 fun _ => (Tree.ret p.1 : Tree S.R X)) =
        Tree.bind (π • p).2.1 fun _ => (Tree.ret (π • p).1 : Tree S.R X) := fun π p => by
    rw [Tree.smul_bind]
    congr 1
    funext u
    rw [Tree.smul_ret]
    rfl
  unfold close
  rw [Tree.smul_bind]
  congr 1
  funext p
  rw [hd π (π⁻¹ • p), smul_inv_smul]

variable (𝒮 : M.Sched)

theorem proof_smul_seqS (π : FinPerm 𝔸) (c : Tree S.R (X × Th 𝔸 S))
    (k : X → Tree S.R (Y × Th 𝔸 S)) :
    π • 𝒮.seqS c k = 𝒮.seqS (π • c) fun x => π • k (π⁻¹ • x) := by
  unfold seqS
  rw [Tree.smul_bind]
  congr 1
  funext p
  show π • Tree.bind (𝒮.race (π⁻¹ • p).2.1 (k (π⁻¹ • p).1)) 𝒮.after =
    Tree.bind (𝒮.race p.2.1 (π • k (π⁻¹ • p.1))) 𝒮.after
  rw [Tree.smul_bind, 𝒮.smul_race, ← FsTree.smul_val]
  have e : π • (π⁻¹ • p).2 = p.2 := congrArg Prod.snd (smul_inv_smul π p)
  rw [e]
  congr 1
  funext q
  rw [𝒮.smul_after, smul_inv_smul]

theorem proof_smul_pairTh (π : FinPerm 𝔸) (p : (X × Th 𝔸 S) × (Y × Th 𝔸 S)) :
    π • 𝒮.pairTh p = 𝒮.pairTh (π • p) := by
  unfold pairTh
  rw [Tree.smul_ret]
  show Tree.ret ((π • p.1.1, π • p.2.1), π • Tree.fs 𝔸 (𝒮.join2 p.1.2.1 p.2.2.1)) = _
  rw [Tree.smul_fs, 𝒮.smul_join2]
  rfl

theorem proof_smul_joinP (π : FinPerm 𝔸) (c₁ : Tree S.R (X × Th 𝔸 S))
    (c₂ : Tree S.R (Y × Th 𝔸 S)) : π • 𝒮.joinP c₁ c₂ = 𝒮.joinP (π • c₁) (π • c₂) := by
  unfold joinP
  rw [Tree.smul_bind, 𝒮.smul_inter]
  congr 1
  funext p
  rw [𝒮.proof_smul_pairTh, smul_inv_smul]

end Sched

theorem Safe.proof_frameS {I : Set W} {D : Finset 𝔸} {c : Tree S.R (X × Th 𝔸 S)} {h f k : W}
    {Q : Finset 𝔸 → Set (X × W)} {F : Set W} (hf : f ∈ F)
    (s : M.Safe I D c h (spawnPost M I Q)) (hj : Join h f k) :
    M.Safe I D c k (spawnPost M I fun D => starPost (Q D) F) := by
  refine (s.frame hj).conseq fun D => ?_
  rintro ⟨⟨x, t⟩, k'⟩ ⟨h₀, hj₀, h₁, h₂, hj₁, hm, hsafe⟩
  obtain ⟨y, hy, hy'⟩ := join_assoc hj₁ hj₀
  obtain ⟨a, ha, ha'⟩ := join_assoc' hy' (join_comm hy)
  exact ⟨a, h₂, ha', ⟨h₁, f, hm, hf, ha⟩, hsafe⟩

theorem Safe.proof_joinP (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {c₁ : Tree S.R (X × Th 𝔸 S)}
    {c₂ : Tree S.R (Y × Th 𝔸 S)} {h₁ h₂ k : W} {Q₁ : Finset 𝔸 → Set (X × W)}
    {Q₂ : Finset 𝔸 → Set (Y × W)} (hQ₁ : Monotone Q₁) (hQ₂ : Monotone Q₂)
    (s₁ : M.Safe I D c₁ h₁ (spawnPost M I Q₁)) (s₂ : M.Safe I D c₂ h₂ (spawnPost M I Q₂))
    (hj : Join h₁ h₂ k) :
    M.Safe I D (𝒮.joinP c₁ c₂) k (spawnPost M I fun D => parPost 𝔸 (Q₁ D) (Q₂ D)) := by
  refine Safe.bind (sd := ∅) (fun π _ p => 𝒮.proof_smul_pairTh π p) (Finset.empty_subset _)
    (Safe.inter 𝒮 (monotone_spawnPost hQ₁) (monotone_spawnPost hQ₂) s₁ s₂ hj) ?_
  rintro D' ⟨⟨x, t₁⟩, ⟨y, t₂⟩⟩ k' - hp ⟨k₁, k₂, hjk, ⟨a₁, b₁, hab₁, hm₁, st₁⟩,
    ⟨a₂, b₂, hab₂, hm₂, st₂⟩⟩
  obtain ⟨a, ab, ha, hab, hk'⟩ := join_unpart hab₁ hab₂ hjk
  obtain ⟨b, hb, hk''⟩ := join_assoc hab hk'
  have hj2 : Supports (↑D' : Set 𝔸) (𝒮.join2 t₁.1 t₂.1) := fun π hπ => by
    rw [𝒮.smul_join2, st₁.supports π hπ, st₂.supports π hπ]
  refine safe_ret (fun π hπ => ?_) ⟨a, b, hk'', ⟨a₁, a₂, ha, hm₁, hm₂⟩, ?_⟩
  · show π • 𝒮.pairTh ((x, t₁), (y, t₂)) = 𝒮.pairTh ((x, t₁), (y, t₂))
    rw [𝒮.proof_smul_pairTh, Tree.ret_inj ((Tree.smul_ret π _).symm.trans (hp π hπ))]
  · show M.Safe I D' (Tree.fs 𝔸 (𝒮.join2 t₁.1 t₂.1)).1 b (thPost 𝔸 W)
    rw [Tree.fs_val hj2]
    exact Safe.join2 𝒮 st₁ st₂ hb

end Machine

end SSA
