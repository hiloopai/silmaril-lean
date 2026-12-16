module

public import Silmaril.SSA.PoolBisim.Defs
public import Silmaril.SSA.Krishnaswami.Thread.TEqSmul.Thms

/-!
# First-segment refinement under fresh names and permutations

These proofs adapt Neel Krishnaswami’s equality proofs in *ssa-v2*,
`lean/SSA/Thread/{TEq,TEqLaws,TEqSmul}.lean`, to `Machine.RelHalf`.
See `NOTICES/KrishnaswamiSSA` for the source revision and attribution.
-/

public section

universe u

namespace SSA.PoolBisim.Proofs
open Machine Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}

theorem ref_weaken {Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D' : Finset 𝔸} (h : M.TRef sem Q Sp D c c' p)
    (hD : D ⊆ D') (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) : M.TRef sem Q' Sp' D' c c' p := by
  refine TRef.coind (fun Q' Sp' D' c c' p => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸), D ⊆ D' ∧
      (∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q' D₂) ∧ (∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp' D₂) ∧
      M.TRef sem Q Sp D c c' p) ?_ ⟨Q, Sp, D, hD, hQ, hSp, h⟩
  clear h hD hQ hSp
  rintro Q' Sp' D' c c' p ⟨Q, Sp, D, hD, hQ, hSp, h⟩
  have hF := h.unfold
  exact ⟨hF.part.trans hD, hF.safe.weaken hD hQ hSp, hF.safe'.weaken hD hQ hSp,
    hF.seg.mono hD fun G e e' h' he => he.map fun m G' c c' p' hr =>
      Or.inl ⟨_, _, G', subset_rfl, m.post_sub hQ, m.stop_sub sem hSp, hr⟩⟩

theorem ref_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (h : M.TRef sem Q Sp D c c' p) :
    M.TRef sem Q' Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) := by
  let R : TEqRel 𝔸 S W Fml X := fun Q' Sp' D' c₁ c₁' p₁ => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) ∧
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) ∧
      M.TRef sem Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • c₁) (π⁻¹ • c₁') (π⁻¹ • p₁)
  refine TRef.coind R ?_
    ⟨Q, Sp, hQ, hSp, by rwa [FinPerm.map_map_inv, inv_smul_smul, inv_smul_smul, inv_smul_smul]⟩
  clear h hQ hSp
  rintro Q' Sp' D' c₁ c₁' p₁ ⟨Q, Sp, hQ, hSp, h⟩
  have hF := h.unfold
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Finset.map_subset_map (f := π.toEmbedding).2 hF.part
    rwa [map_supp, smul_inv_smul, FinPerm.map_inv_map] at this
  · exact (hF.safe.smul hE hsem π hQ hSp).cast (FinPerm.map_inv_map π D') (smul_inv_smul π c₁)
      (smul_inv_smul π p₁)
  · exact (hF.safe'.smul hE hsem π hQ hSp).cast (FinPerm.map_inv_map π D') (smul_inv_smul π c₁')
      (smul_inv_smul π p₁)
  · have h1 := hF.seg.smul hE π
    rw [FinPerm.map_inv_map, Tree.smul_cut, Tree.smul_cut, smul_inv_smul, smul_inv_smul] at h1
    have h2 : π • (π⁻¹ • p₁).1 = p₁.1 := smul_inv_smul π p₁.1
    rw [h2] at h1
    refine h1.mono subset_rfl fun G e e' h' he => ?_
    have h3 := he.smul (R' := fun Q Sp D c c' p => R Q Sp D c c' p ∨ M.TRef sem Q Sp D c c' p)
      (Q' := Q') (Sp' := Sp') hsem π
      fun m G' c c' p' hr => Or.inl ⟨_, _, m.post_perm π hQ, m.stop_perm hsem π hSp, by
        rwa [FinPerm.map_map_inv, inv_smul_smul, inv_smul_smul, inv_smul_smul]⟩
    rw [FinPerm.map_inv_map, smul_inv_smul, smul_inv_smul] at h3
    have h4 : π • ((π⁻¹ • h', (π⁻¹ • p₁).2) : Part 𝔸 W Fml) = (h', p₁.2) := by
      show (π • π⁻¹ • h', π • π⁻¹ • p₁.2) = _
      rw [smul_inv_smul, smul_inv_smul]
    rwa [h4] at h3

theorem ref_thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} (hp : supp p ⊆ D)
    (hs : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p)
    (hs' : M.SafeD sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (hκ : ∀ G, D ⊆ G → NodeRel sem (M.TRef sem) Q Sp G k v κ κ' p) :
    M.TRef sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p :=
  TRef.fold ⟨hp, hs, hs', by
    rw [Tree.cut_thr, Tree.cut_thr]
    exact RelHalf.ret fun G hG => Or.inr ⟨_, _, k, v, κ, κ', rfl, rfl, Tree.fs_val hs.supports,
      Tree.fs_val hs'.supports, hκ G hG⟩⟩

theorem ref_thrF (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c')
    (hs : M.SafeD sem Q Sp D (Tree.thrF c) p) (hs' : M.SafeD sem Q Sp D (Tree.thrF c') p)
    (href : M.RefNom D c c' p.1) : M.TRef sem Q Sp D (Tree.thrF c) (Tree.thrF c') p :=
  TRef.fold ⟨hp, hs, hs', by
    rw [Tree.cut_thrF, Tree.cut_thrF]
    refine RelHalf.bind hE hI hW hc hc' (supp_fst_sub hp) (Tree.funSupports_ret_inl _)
      (Tree.funSupports_ret_inl _) (href.relHalf hE hc' (supp_fst_sub hp)) ?_
    intro E _ D₂ q _ _ _ _ B N x h₁ q₁ B' x' _ _ e
    subst e
    exact RelHalf.ret fun G _ => Or.inl ⟨x, rfl, rfl⟩⟩

end SSA.PoolBisim.Proofs
