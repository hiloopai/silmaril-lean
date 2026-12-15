module

public import Silmaril.SSA.Krishnaswami.Thread.TEqSmul.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqSmul.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Gives

variable {sem : Fml → Set (Part 𝔸 W Fml)} {G G' : Finset 𝔸} {p p' : Part 𝔸 W Fml}
  {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem not_mem_map {a : 𝔸} (π : FinPerm 𝔸) (h : a ∉ G) : π a ∉ G.map π.toEmbedding :=
  fun h' => h (by rwa [FinPerm.mem_map, FinPerm.inv_apply_self] at h')

omit [Infinite 𝔸] in
private theorem map_insert' (π : FinPerm 𝔸) (a : 𝔸) :
    (insert a G).map π.toEmbedding = insert (π a) (G.map π.toEmbedding) := by
  rw [Finset.map_insert]
  rfl

theorem Gives.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : Gives sem G p k v r m G' p') :
    Gives sem (G.map π.toEmbedding) (π • p) k (π • v) (π • r) (m.perm π) (G'.map π.toEmbedding)
      (π • p') := by
  have hjh : ∀ {a : 𝔸} {Qf : Fml} {x z : Part 𝔸 W Fml}, Join x (hdl W a Qf) z →
      Join (π • x) (hdl W (π a) (π • Qf)) (π • z) := fun {a Qf x z} hj => by
    have := NomSepAlg.join_smul π hj
    rwa [smul_hdl] at this
  have hjc : ∀ {ℓ : 𝔸} {cl : LCell Fml} {x z : Part 𝔸 W Fml}, Join x (cell W ℓ cl) z →
      Join (π • x) (cell W (π ℓ) (π • cl)) (π • z) := fun {ℓ cl x z} hj => by
    have := NomSepAlg.join_smul π hj
    rwa [smul_cell] at this
  cases k with
  | fork =>
    obtain ⟨P, Qf⟩ := v
    obtain ⟨pc, pp, hpc, hj, a, ha, rfl, h⟩ := h
    refine ⟨π • pc, π • pp, hsem π _ _ hpc, NomSepAlg.join_smul π hj, π a, not_mem_map π ha,
      map_insert' π a, ?_⟩
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hj'⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, hjh hj'⟩
  | stop => exact h.elim
  | join =>
    obtain ⟨Qf, p₀, pq, hj, hpq, hj', rfl, rfl⟩ := h
    refine ⟨π • Qf, π • p₀, π • pq, hjh hj, hsem π _ _ hpq, NomSepAlg.join_smul π hj', rfl, ?_⟩
    rw [Finset.map_union, map_supp]
  | detach =>
    obtain ⟨Qf, hj, he, rfl, rfl⟩ := h
    refine ⟨π • Qf, hjh hj, fun pq hpq => ?_, rfl, rfl⟩
    have h1 : π⁻¹ • pq ∈ sem Qf := by
      have := hsem π⁻¹ _ pq hpq
      rwa [inv_smul_smul] at this
    have h2 := he _ h1
    rw [inv_smul_eq_iff] at h2
    rw [h2]
    exact NomSepAlg.smul_emp π
  | newlock =>
    obtain ⟨pR, p₀, hpR, hj, hℓ, hj', rfl, rfl⟩ := h
    exact ⟨π • pR, π • p₀, hsem π _ _ hpR, NomSepAlg.join_smul π hj, not_mem_map π hℓ, hjc hj',
      rfl, map_insert' π _⟩
  | acquire =>
    obtain ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hj₁, hj₂, rfl, rfl⟩ := h
    refine ⟨π • cl, π • p₀, π • pR, π • p₁, hcl, hjc hj, hsem π _ _ hpR, hjc hj₁,
      NomSepAlg.join_smul π hj₂, rfl, ?_⟩
    rw [Finset.map_union, map_supp]
  | release =>
    obtain ⟨cl, p₀, pR, p₁, hcl, hj, hpR, hjR, hj', rfl, rfl⟩ := h
    exact ⟨π • cl, π • p₀, π • pR, π • p₁, hcl, hjc hj, hsem π _ _ hpR,
      NomSepAlg.join_smul π hjR, hjc hj', rfl, rfl⟩
  | destroy =>
    obtain ⟨Rf, p₀, pR, hj, hpR, hj', rfl, rfl⟩ := h
    refine ⟨π • Rf, π • p₀, π • pR, hjc hj, hsem π _ _ hpR, NomSepAlg.join_smul π hj', rfl, ?_⟩
    rw [Finset.map_union, map_supp]

end Gives

section Rel

variable {sem : Fml → Set (Part 𝔸 W Fml)} {R R' : TEqRel 𝔸 S W Fml X}
  {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {G : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {e e' : Tree.End 𝔸 Fml S X}
  {p : Part 𝔸 W Fml}

theorem NodeRel.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hR : ∀ (m : EndMode Fml) G' c c' p', R (m.post Q) (m.stop sem Sp) G' c c' p' →
      R' ((m.perm π).post Q') ((m.perm π).stop sem Sp') (G'.map π.toEmbedding) (π • c) (π • c')
        (π • p'))
    (h : NodeRel sem R Q Sp G k v κ κ' p) :
    NodeRel sem R' Q' Sp' (G.map π.toEmbedding) k (π • v) (fun r => π • κ (π⁻¹ • r))
      (fun r => π • κ' (π⁻¹ • r)) (π • p) := by
  intro r m G' p' hg
  have hg' := hg.proof_smul hsem π⁻¹
  rw [FinPerm.map_map_inv, inv_smul_smul, inv_smul_smul] at hg'
  have := hR _ _ _ _ _ (h _ _ _ _ hg')
  rwa [EndMode.perm_perm_inv, FinPerm.map_inv_map, smul_inv_smul] at this

theorem EndRel.proof_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hR : ∀ (m : EndMode Fml) G' c c' p', R (m.post Q) (m.stop sem Sp) G' c c' p' →
      R' ((m.perm π).post Q') ((m.perm π).stop sem Sp') (G'.map π.toEmbedding) (π • c) (π • c')
        (π • p'))
    (h : EndRel sem R Q Sp G e e' p) :
    EndRel sem R' Q' Sp' (G.map π.toEmbedding) (π • e) (π • e') (π • p) := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, κ, κ', rfl, rfl, e3, e4, hn⟩
  · exact Or.inl ⟨π • x, rfl, rfl⟩
  · refine Or.inr ⟨π • t, π • t', k, π • v, fun r => π • κ (π⁻¹ • r), fun r => π • κ' (π⁻¹ • r),
      rfl, rfl, ?_, ?_, hn.proof_smul hsem π hR⟩
    · rw [FsTree.smul_val, e3]
      exact Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr k) v κ
    · rw [FsTree.smul_val, e4]
      exact Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr k) v κ'

end Rel

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem TEq.proof_smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (h : M.TEq sem Q Sp D c c' p) :
    M.TEq sem Q' Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) := by
  refine TEq.coind (fun Q' Sp' D' c₁ c₁' p₁ => ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) ∧
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) ∧
      M.TEq sem Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • c₁) (π⁻¹ • c₁') (π⁻¹ • p₁)) ?_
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
    have h3 := he.proof_smul (R' := fun Q Sp D c c' p => (∃ (Q₀ : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
        (Sp₀ : Finset 𝔸 → Set (Part 𝔸 W Fml)),
        (∀ D₁ y, y ∈ Q₀ D₁ → π • y ∈ Q (D₁.map π.toEmbedding)) ∧
        (∀ D₁ y, y ∈ Sp₀ D₁ → π • y ∈ Sp (D₁.map π.toEmbedding)) ∧
        M.TEq sem Q₀ Sp₀ (D.map π⁻¹.toEmbedding) (π⁻¹ • c) (π⁻¹ • c') (π⁻¹ • p)) ∨
        M.TEq sem Q Sp D c c' p) (Q' := Q') (Sp' := Sp') hsem π
      fun m G' c c' p' hr => Or.inl ⟨_, _, m.post_perm π hQ, m.stop_perm hsem π hSp, by
        rwa [FinPerm.map_map_inv, inv_smul_smul, inv_smul_smul, inv_smul_smul]⟩
    rw [FinPerm.map_inv_map, smul_inv_smul, smul_inv_smul] at h3
    have h4 : π • ((π⁻¹ • h', (π⁻¹ • p₁).2) : Part 𝔸 W Fml) = (h', p₁.2) := by
      show (π • π⁻¹ • h', π • π⁻¹ • p₁.2) = _
      rw [smul_inv_smul, smul_inv_smul]
    rwa [h4] at h3

theorem TEq.proof_smul_image (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : M.TEq sem Q Sp D c c' p) :
    M.TEq sem (fun D' => π • Q (D'.map π⁻¹.toEmbedding))
      (fun D' => π • Sp (D'.map π⁻¹.toEmbedding)) (D.map π.toEmbedding) (π • c) (π • c')
      (π • p) :=
  h.proof_smul hE hsem π
    (fun D₁ y hy => by
      show π • y ∈ π • Q ((D₁.map π.toEmbedding).map π⁻¹.toEmbedding)
      rw [FinPerm.map_map_inv]
      exact Set.smul_mem_smul_set hy)
    (fun D₁ y hy => by
      show π • y ∈ π • Sp ((D₁.map π.toEmbedding).map π⁻¹.toEmbedding)
      rw [FinPerm.map_map_inv]
      exact Set.smul_mem_smul_set hy)

end Machine

end SSA
