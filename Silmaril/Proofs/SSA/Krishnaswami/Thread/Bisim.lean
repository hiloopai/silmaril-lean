module

public import Silmaril.SSA.Krishnaswami.Thread.Bisim.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Bisim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Ends

variable {R R' R₁ R₂ : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
  {e e' e'' : Tree.End 𝔸 Fml S X}

omit [Infinite 𝔸] in
theorem EndBisim.proof_comp (h₁ : EndBisim R₁ e e') (h₂ : EndBisim R₂ e' e'') :
    EndBisim (fun a b => ∃ m, R₁ a m ∧ R₂ m b) e e'' := by
  rcases h₁ with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, κ, κ', rfl, rfl, e3, e4, hn₁⟩
  · rcases h₂ with ⟨x', hx, rfl⟩ | ⟨_, _, _, _, _, _, hx, -⟩
    · cases hx
      exact Or.inl ⟨x, rfl, rfl⟩
    · cases hx
  · rcases h₂ with ⟨x', hx, -⟩ | ⟨t₂, t'', k₂, v₂, κ₂, κ'', hx, rfl, e5, e6, hn₂⟩
    · cases hx
    · obtain rfl : t' = t₂ := Sum.inr.inj hx
      have hnode := e4.symm.trans e5
      cases Tree.node_act_inj hnode
      obtain rfl : κ' = κ₂ := Tree.node_inj hnode
      exact Or.inr ⟨t, t'', k, v, κ, κ'', rfl, rfl, e3, e6, fun r => ⟨κ' r, hn₁ r, hn₂ r⟩⟩

omit [Infinite 𝔸] in
theorem EndBisim.proof_smul (π : FinPerm 𝔸) (hR : ∀ a b, R a b → R' (π • a) (π • b))
    (h : EndBisim R e e') : EndBisim R' (π • e) (π • e') := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨t, t', k, v, κ, κ', rfl, rfl, e3, e4, hn⟩
  · exact Or.inl ⟨π • x, rfl, rfl⟩
  · refine Or.inr ⟨π • t, π • t', k, π • v, fun r => π • κ (π⁻¹ • r), fun r => π • κ' (π⁻¹ • r),
      rfl, rfl, ?_, ?_, fun r => hR _ _ (hn (π⁻¹ • r))⟩
    · rw [FsTree.smul_val, e3]
      exact Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr k) v κ
    · rw [FsTree.smul_val, e4]
      exact Tree.smul_node_mk (S := thrSigF 𝔸 Fml S) π (.inr k) v κ'

end Ends

namespace Machine

variable (M : Machine 𝔸 S W)

variable {M}

variable {R R' : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X}

theorem BisimF.proof_mono (hR : ∀ a b, R a b → R' a b) (h : M.BisimF R c c') : M.BisimF R' c c' :=
  ⟨h.fs, h.fs', fun D h₀ hc hc' hh =>
    (h.seg D h₀ hc hc' hh).mono subset_rfl fun _ _ _ _ he => he.mono hR⟩

theorem Bisim.proof_unfold (h : M.Bisim c c') : M.BisimF M.Bisim c c' := by
  obtain ⟨R, hR, hstep⟩ := h
  exact (hstep _ _ hR).proof_mono fun a b h => ⟨R, h, hstep⟩

theorem Bisim.proof_coind (R : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop)
    (hstep : ∀ c c', R c c' → M.BisimF (fun a b => R a b ∨ M.Bisim a b) c c') (h : R c c') :
    M.Bisim c c' :=
  ⟨fun a b => R a b ∨ M.Bisim a b, Or.inl h, fun c c' h => h.elim (hstep c c') fun h =>
    h.proof_unfold.proof_mono fun _ _ h => Or.inr h⟩

theorem Bisim.proof_symm (h : M.Bisim c c') : M.Bisim c' c := by
  refine Bisim.proof_coind (fun c c' => M.Bisim c' c) ?_ h
  intro c c' h
  have hF := h.proof_unfold
  exact ⟨hF.fs', hF.fs, fun D h₀ hc hc' hh =>
    (hF.seg D h₀ hc' hc hh).symm.mono subset_rfl fun _ _ _ _ he =>
      (EndBisim.symm he).mono fun _ _ hr => Or.inl hr⟩

theorem Bisim.proof_refl (hc : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) : M.Bisim c c := by
  refine Bisim.proof_coind (fun c c' => c = c' ∧ ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) ?_ ⟨rfl, hc⟩
  clear hc
  rintro c _ ⟨rfl, hc⟩
  refine ⟨hc, hc, fun D h₀ _ _ _ => RelNom.refl ?_⟩
  intro E _ D₂ q _ _ _ _ B N e h' q'' ex
  cases e with
  | inl x => exact Or.inl ⟨x, rfl, rfl⟩
  | inr t =>
    obtain ⟨k, v, κ, et⟩ := AExits.cut_end ex rfl hc t rfl
    exact Or.inr ⟨t, t, k, v, κ, κ, rfl, rfl, et, et, fun r => Or.inl ⟨rfl, Tree.fs_sub_of_fs et r⟩⟩

theorem Bisim.proof_smul (hE : M.Equivariant) (π : FinPerm 𝔸) (h : M.Bisim c c') :
    M.Bisim (π • c) (π • c') := by
  refine Bisim.proof_coind (fun c₁ c₁' => M.Bisim (π⁻¹ • c₁) (π⁻¹ • c₁')) ?_
    (by rwa [inv_smul_smul, inv_smul_smul])
  clear h
  intro c₁ c₁' h
  have hF := h.proof_unfold
  have back : ∀ {a : Tree (thrSigF 𝔸 Fml S).R X},
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (π⁻¹ • a)) →
      ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) a := fun {a} ⟨s, hs⟩ => by
    have := supports_map_smul π hs
    rw [smul_inv_smul] at this
    exact ⟨_, this⟩
  refine ⟨back hF.fs, back hF.fs', fun D h₀ hc hc' hh => ?_⟩
  have hh' : supp (π⁻¹ • h₀) ⊆ D.map π⁻¹.toEmbedding := by
    rw [← map_supp]
    exact Finset.map_subset_map.2 hh
  have h1 := (hF.seg (D.map π⁻¹.toEmbedding) (π⁻¹ • h₀) (supports_map_smul π⁻¹ hc)
    (supports_map_smul π⁻¹ hc') hh').smul hE π
  rw [FinPerm.map_inv_map, Tree.smul_cut, Tree.smul_cut, smul_inv_smul, smul_inv_smul,
    smul_inv_smul] at h1
  refine h1.mono subset_rfl fun G e e' h' he => ?_
  have h3 := he.proof_smul (R' := fun a b => M.Bisim (π⁻¹ • a) (π⁻¹ • b) ∨ M.Bisim a b) π
    fun a b hr => Or.inl (by rwa [inv_smul_smul, inv_smul_smul])
  rwa [smul_inv_smul, smul_inv_smul] at h3

theorem Bisim.proof_coind_perm (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (R : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R X → Prop)
    (hstep : ∀ c c', R c c' → (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) ∧
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c') ∧ ∀ h : W, ∃ D : Finset 𝔸,
        M.RelNom (fun _ e e' _ => EndBisim (fun a b => R a b ∨ M.Bisim a b) e e') D (Tree.cut c)
          (Tree.cut c') h)
    (h : R c c') : M.Bisim c c' := by
  refine Bisim.proof_coind (fun c c' => ∃ π : FinPerm 𝔸, R (π • c) (π • c')) ?_
    ⟨1, by rwa [one_smul, one_smul]⟩
  clear h
  rintro c c' ⟨π, h⟩
  obtain ⟨hfs, hfs', hseg⟩ := hstep _ _ h
  have back : ∀ {a : Tree (thrSigF 𝔸 Fml S).R X},
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) (π • a)) →
      ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) a := fun {a} ⟨s, hs⟩ => by
    have := supports_map_smul π⁻¹ hs
    rw [inv_smul_smul] at this
    exact ⟨_, this⟩
  refine ⟨back hfs, back hfs', fun D₁ h₀ hc hc' hh => ?_⟩
  obtain ⟨D, hr⟩ := hseg (π • h₀)
  have h1 := hr.smul hE π⁻¹
  rw [Tree.smul_cut, Tree.smul_cut, inv_smul_smul, inv_smul_smul, inv_smul_smul] at h1
  have h2 := h1.forget hE hI hW (Tree.supports_cut hc) (Tree.supports_cut hc') hh
  refine h2.mono subset_rfl ?_
  rintro G e e' h' ⟨σ, G₁, -, -, he⟩
  rw [inv_inv, ← mul_smul, ← mul_smul] at he
  have h3 := he.proof_smul (R' := fun a b => (∃ π : FinPerm 𝔸, R (π • a) (π • b)) ∨ M.Bisim a b)
    (π * σ)⁻¹ fun a b hr => hr.elim
      (fun hr => Or.inl ⟨π * σ, by rwa [smul_inv_smul, smul_inv_smul]⟩)
      fun hr => Or.inr (hr.proof_smul hE _)
  rwa [inv_smul_smul, inv_smul_smul] at h3

theorem proof_bisim_iff_exists (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) :
    M.Bisim c c' ↔ (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) ∧
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c') ∧ ∀ h : W, ∃ D : Finset 𝔸,
        M.RelNom (fun _ e e' _ => EndBisim M.Bisim e e') D (Tree.cut c) (Tree.cut c') h := by
  constructor
  · intro h
    have hF := h.proof_unfold
    obtain ⟨s, hs⟩ := hF.fs
    obtain ⟨s', hs'⟩ := hF.fs'
    refine ⟨⟨s, hs⟩, ⟨s', hs'⟩, fun h₀ => ⟨s ∪ s' ∪ supp h₀, hF.seg _ h₀ ?_ ?_ ?_⟩⟩
    · exact hs.mono (Finset.coe_subset.2
        (Finset.subset_union_left.trans Finset.subset_union_left))
    · exact hs'.mono (Finset.coe_subset.2
        (Finset.subset_union_right.trans Finset.subset_union_left))
    · exact Finset.subset_union_right
  · rintro ⟨hfs, hfs', hseg⟩
    refine Bisim.proof_coind_perm hE hI hW (fun a b => a = c ∧ b = c') ?_ ⟨rfl, rfl⟩
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨hfs, hfs', fun h₀ => ?_⟩
    obtain ⟨D, hr⟩ := hseg h₀
    exact ⟨D, hr.mono subset_rfl fun _ _ _ _ he => he.mono fun _ _ hr => Or.inr hr⟩

theorem Bisim.proof_trans (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (h₁ : M.Bisim c c') (h₂ : M.Bisim c' c'') : M.Bisim c c'' := by
  refine Bisim.proof_coind_perm hE hI hW (fun a b => ∃ m, M.Bisim a m ∧ M.Bisim m b) ?_ ⟨c', h₁, h₂⟩
  clear h₁ h₂
  rintro c c'' ⟨c', h₁, h₂⟩
  have hF₁ := h₁.proof_unfold
  have hF₂ := h₂.proof_unfold
  obtain ⟨s, hs⟩ := hF₁.fs
  obtain ⟨s', hs'⟩ := hF₁.fs'
  obtain ⟨s'', hs''⟩ := hF₂.fs'
  refine ⟨hF₁.fs, hF₂.fs', fun h₀ => ⟨s ∪ s' ∪ s'' ∪ supp h₀, ?_⟩⟩
  have k : s ⊆ s ∪ s' ∪ s'' ∪ supp h₀ := fun a ha => by
    simp only [Finset.mem_union]
    tauto
  have k' : s' ⊆ s ∪ s' ∪ s'' ∪ supp h₀ := fun a ha => by
    simp only [Finset.mem_union]
    tauto
  have k'' : s'' ⊆ s ∪ s' ∪ s'' ∪ supp h₀ := fun a ha => by
    simp only [Finset.mem_union]
    tauto
  have seg₁ := hF₁.seg _ h₀ (hs.mono (Finset.coe_subset.2 k)) (hs'.mono (Finset.coe_subset.2 k'))
    Finset.subset_union_right
  have seg₂ := hF₂.seg _ h₀ (hs'.mono (Finset.coe_subset.2 k'))
    (hs''.mono (Finset.coe_subset.2 k'')) Finset.subset_union_right
  refine (seg₁.trans seg₂).mono subset_rfl ?_
  rintro G e e'' h' ⟨G₁, G₂, e', -, ra, rb⟩
  exact (ra.proof_comp rb).mono fun a b hr => Or.inl hr

end Machine

end SSA
