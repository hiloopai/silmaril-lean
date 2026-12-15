module

public import Silmaril.SSA.Krishnaswami.Par.RelNom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/RelNomSmul.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X']
  {ρ ρ' : Finset 𝔸 → X → X' → W → Prop} {s s' : Finset 𝔸} {c : Tree S.R X}
  {c' : Tree S.R X'} {h : W}

theorem RelHalf.proof_mono_exits (hr : M.RelHalf ρ s c c' h)
    (hρ : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → ρ' (D ∪ N ∪ (B ∪ B')) x x' h₁) :
    M.RelHalf ρ' s c c' h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ?_, hr.covers, hr.divAt, hr.infs⟩
  obtain ⟨B', x', e', hd, hr'⟩ := hr.exits E D q hsD hN hq hf B N x h' q'' e F
  exact ⟨B', x', e', hd, hρ E D q hsD hN hq hf B N x h' q'' B' x' e e' hr'⟩

theorem RelNom.proof_mono_exits (hr : M.RelNom ρ s c c' h)
    (hρ : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
      E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
      ∀ (B N : Finset 𝔸) (x : X) (h₁ : W) (q₁ : E.Q) (B' : Finset 𝔸) (x' : X'),
        M.AExits E D c h q B N x h₁ q₁ → M.AExits E D c' h q B' N x' h₁ q₁ →
        ρ (D ∪ N ∪ (B ∪ B')) x x' h₁ → ρ' (D ∪ N ∪ (B ∪ B')) x x' h₁) :
    M.RelNom ρ' s c c' h :=
  ⟨hr.left.proof_mono_exits hρ,
    hr.right.proof_mono_exits fun E _ D q a b k f B' N x' h₁ q₁ B x e' e r => by
      have := hρ E D q a b k f B N x h₁ q₁ B' x' e e' (by rwa [Finset.union_comm B B'])
      rwa [Finset.union_comm B B'] at this⟩

omit [Infinite 𝔸] in
private theorem disj_map {B B' F : Finset 𝔸} (π : FinPerm 𝔸)
    (hd : Disjoint (B' \ B.map π⁻¹.toEmbedding) (F.map π⁻¹.toEmbedding)) :
    Disjoint (B'.map π.toEmbedding \ B) F := by
  rw [Finset.disjoint_left] at hd ⊢
  intro a ha haF
  obtain ⟨k1, k2⟩ := Finset.mem_sdiff.1 ha
  rw [FinPerm.mem_map] at k1
  refine hd (Finset.mem_sdiff.2 ⟨k1, fun hb => k2 ?_⟩) ?_
  · rw [FinPerm.mem_map, inv_inv, FinPerm.apply_inv_self] at hb
    exact hb
  · rw [FinPerm.mem_map, inv_inv, FinPerm.apply_inv_self]
    exact haF

theorem RelHalf.proof_smul (hE : M.Equivariant) (π : FinPerm 𝔸) (hr : M.RelHalf ρ s c c' h) :
    M.RelHalf (fun G x x' h' =>
        ρ (G.map π⁻¹.toEmbedding) (π⁻¹ • x) (π⁻¹ • x') (π⁻¹ • h'))
      (s.map π.toEmbedding) (π • c) (π • c') (π • h) := by
  have down : ∀ (E : Env 𝔸 W) (q N acc q'), E.move q N acc q' →
      (E.twist π).move q (N.map π⁻¹.toEmbedding) acc q' := fun E q N acc q' hm => by
    change E.move q ((N.map π⁻¹.toEmbedding).map π.toEmbedding) acc q'
    rwa [FinPerm.map_inv_map]
  have up : ∀ (E : Env 𝔸 W) (q : E.Q), E.frame q = π • (E.twist π).frame q := fun E q =>
    (smul_inv_smul π (E.frame q)).symm
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ?_,
    fun E _ D q hsD hN hq hf q' hcv => ?_, fun E _ D q hsD hN hq hf q' hdv => ?_,
    fun E _ D q hsD hN hq hf hi => ?_⟩
  all_goals
    have hs' : s ⊆ D.map π⁻¹.toEmbedding := fun a ha => by
      rw [FinPerm.mem_map, inv_inv]
      exact hsD (by rw [FinPerm.mem_map, FinPerm.inv_apply_self]; exact ha)
    have hq' : @Supports 𝔸 (E.twist π).Q _ (↑(D.map π⁻¹.toEmbedding) : Set 𝔸) q :=
      (Env.supports_twist (E := E) (π := π)).2 (by rwa [FinPerm.map_inv_map])
    have hf' : (E.twist π).Fits h q := by
      have := hf.transport (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl)
      rwa [inv_smul_smul] at this
  · have h1 := e.transport hE (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl) (down E)
    rw [inv_smul_smul, inv_smul_smul] at h1
    obtain ⟨B', x', e', hdis, hρ⟩ := hr.exits (E.twist π) _ q hs' (hN.twist π) hq' hf'
      _ _ _ _ _ h1 (F.map π⁻¹.toEmbedding)
    have h3 := e'.transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π (up E)
      (fun _ _ _ _ hm => hm)
    rw [FinPerm.map_inv_map, FinPerm.map_inv_map, smul_inv_smul] at h3
    refine ⟨B'.map π.toEmbedding, π • x', h3, disj_map π hdis, ?_⟩
    show ρ ((D ∪ N ∪ (B ∪ B'.map π.toEmbedding)).map π⁻¹.toEmbedding) (π⁻¹ • x) (π⁻¹ • π • x')
      (π⁻¹ • h')
    rw [Finset.map_union, Finset.map_union, Finset.map_union, FinPerm.map_map_inv, inv_smul_smul]
    exact hρ
  · have h1 := hcv.transport hE (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl)
      (down E)
    rw [inv_smul_smul, inv_smul_smul] at h1
    have h2 := hr.covers (E.twist π) _ q hs' (hN.twist π) hq' hf' _ h1
    have h3 := h2.transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π (up E)
      (fun _ _ _ _ hm => hm)
    rwa [FinPerm.map_inv_map] at h3
  · have h1 := hdv.transport hE (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl)
      (down E)
    rw [inv_smul_smul, inv_smul_smul] at h1
    have h2 := hr.divAt (E.twist π) _ q hs' (hN.twist π) hq' hf' _ h1
    have h3 := h2.transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π (up E)
      (fun _ _ _ _ hm => hm)
    rwa [FinPerm.map_inv_map] at h3
  · have h1 := hi.transport hE (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl)
      (down E)
    rw [inv_smul_smul, inv_smul_smul] at h1
    have h2 := hr.infs (E.twist π) _ q hs' (hN.twist π) hq' hf' h1
    have h3 := h2.transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π (up E)
      (fun _ _ _ _ hm => hm)
    rwa [FinPerm.map_inv_map] at h3

omit [Infinite 𝔸] in
private theorem disj_back {B B₁ F : Finset 𝔸} (π : FinPerm 𝔸)
    (hd : Disjoint (B₁ \ B.map π.toEmbedding) (F.map π.toEmbedding)) :
    Disjoint (B₁.map π⁻¹.toEmbedding \ B) F := by
  have := disj_map (B := B) (B' := B₁) (F := F) π⁻¹ (by rwa [inv_inv])
  exact this

omit [Infinite 𝔸] in
private theorem forget_sub {D s' N B B₁ : Finset 𝔸} (π : FinPerm 𝔸) (hπ : ∀ a ∈ D, π a = a) :
    (D ∪ N ∪ (B ∪ B₁.map π⁻¹.toEmbedding)).map π.toEmbedding ⊆
      D ∪ s' ∪ N.map π.toEmbedding ∪ (B.map π.toEmbedding ∪ B₁) := by
  rw [Finset.map_union, Finset.map_union, Finset.map_union, FinPerm.map_inv_map,
    FinPerm.map_eq_of_fixes hπ]
  intro a ha
  simp only [Finset.mem_union] at ha ⊢
  tauto

theorem RelHalf.proof_forget (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : Supports (↑s : Set 𝔸) c) (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s)
    (hr : M.RelHalf ρ s' c c' h) :
    M.RelHalf (fun G x x' h' => ∃ (π : FinPerm 𝔸) (G₁ : Finset 𝔸), (∀ a ∈ s, π a = a) ∧
        G.map π.toEmbedding ⊆ G₁ ∧ ρ G₁ (π • x) (π • x') (π • h')) s c c' h := by
  refine ⟨fun E _ D q hsD hN hq hf B N x h' q'' e F => ?_,
    fun E _ D q hsD hN hq hf q' hcv => ?_, fun E _ D q hsD hN hq hf q' hdv => ?_,
    fun E _ D q hsD hN hq hf hi => ?_⟩
  all_goals
    have kn : AKnown E D c h q := ⟨hN, hc.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
    have kn' : AKnown E D c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
    have hN' : E.Named (D ∪ s') := hN.mono Finset.subset_union_left
    have hq' : Supports (↑(D ∪ s') : Set 𝔸) q :=
      hq.mono (Finset.coe_subset.2 Finset.subset_union_left)
  · obtain ⟨π, hπ, e'⟩ := e.rename hE kn subset_rfl (D ∪ s')
    obtain ⟨B₁, x₁, e₁, hdis, hρ⟩ := hr.exits E (D ∪ s') q Finset.subset_union_right hN' hq' hf
      _ _ _ _ _ e' (F.map π.toEmbedding)
    have hπ' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
    have e₂ := e₁.smul hE hN hπ'
    rw [hc' π⁻¹ (fun a ha => hπ' a (hsD (Finset.mem_coe.1 ha))),
      smul_eq_of_fixes_supp (fun a ha => hπ' a (hsD (hh ha))),
      hq π⁻¹ (fun a ha => hπ' a (Finset.mem_coe.1 ha)), FinPerm.map_map_inv, inv_smul_smul,
      inv_smul_smul] at e₂
    have hD : D ⊆ (D ∪ s').map π⁻¹.toEmbedding :=
      FinPerm.subset_map_of_fixes hπ' Finset.subset_union_left
    have e₃ := e₂.change (D' := D) (Finset.disjoint_union_left.2
      ⟨(e₂.disjoint.mono_right Finset.subset_union_left).mono_right hD,
        e₂.names_disjoint.mono_right hD⟩)
    refine ⟨B₁.map π⁻¹.toEmbedding, π⁻¹ • x₁, e₃, disj_back π hdis, π, _,
      fun a ha => hπ a (hsD ha), forget_sub (s' := s') π hπ, ?_⟩
    rw [smul_inv_smul]
    exact hρ
  · obtain ⟨B, N, c₁, h₁, r⟩ := aCovers_iff.1 hcv
    obtain ⟨π, hπ, r'⟩ := r.rename hE kn subset_rfl (D ∪ s')
    exact (hr.covers E (D ∪ s') q Finset.subset_union_right hN' hq' hf _ r'.covers).back hE hN
      hπ Finset.subset_union_left kn'.tree kn'.part hq
  · obtain ⟨B, N, c₁, h₁, r, hd⟩ := aDivAt_iff.1 hdv
    obtain ⟨π, hπ, hd'⟩ := r.divAt_change hE hI hW kn subset_rfl
      (Finset.subset_union_left (s₂ := s')) hd
    exact (hr.divAt E (D ∪ s') q Finset.subset_union_right hN' hq' hf _ hd').back hE hN
      hπ Finset.subset_union_left kn'.tree kn'.part hq
  · have h1 := AInfs.change hE hI hW kn subset_rfl (Finset.subset_union_left (s₂ := s')) hi
    have h2 := hr.infs E (D ∪ s') q Finset.subset_union_right hN' hq' hf h1
    exact AInfs.change hE hI hW kn' Finset.subset_union_left subset_rfl h2

end Machine

end SSA
