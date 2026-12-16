module

public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongNom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace AKnown

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}
  [MulAction (FinPerm 𝔸) E.Q] {G G' : Finset 𝔸} {c c' : Tree S.R X} {h h' w w' : W} {q q' : E.Q}
  {B N : Finset 𝔸}

theorem proof_step (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (k : AKnown E G c h q)
    (hj : Join h (E.frame q) w) (hs : M.Step c w B c' w') (hj' : Join h' (E.frame q) w') :
    AKnown E (G ∪ B) c' h' q := by
  have hw : supp w ⊆ G := by
    rw [hW _ _ _ hj]
    exact Finset.union_subset k.part (k.env.supp_frame k.state)
  obtain ⟨h1, h2⟩ := hs.supports hI k.tree
  rw [Finset.union_eq_left.2 hw] at h1 h2
  exact ⟨k.env.mono Finset.subset_union_left, h1,
    fun a ha => h2 (by rw [hW _ _ _ hj']; exact Finset.mem_union_left _ ha),
    k.state.mono (Finset.coe_subset.2 Finset.subset_union_left)⟩

theorem proof_move {acc : Bool} (k : AKnown E G c h q) (hm : E.move q N acc q') :
    AKnown E (G ∪ N) c h q' :=
  ⟨k.env.mono Finset.subset_union_left, k.tree.mono (Finset.coe_subset.2 Finset.subset_union_left),
    k.part.trans Finset.subset_union_left, k.env.made G q N acc q' subset_rfl k.state hm⟩

theorem proof_supp_ret {x : X} (k : AKnown E G (Tree.ret x : Tree S.R X) h q) : supp x ⊆ G :=
  supp_subset fun π hπ => by
    have := k.tree π hπ
    rw [Tree.smul_ret] at this
    exact Tree.ret_inj this

end AKnown

theorem _root_.SSA.Nom.Res.proof_mk_empty_eq {α : Type*} [Nominal 𝔸 α] {B : Finset 𝔸} {x x' : α}
    (h : Res.mk ∅ x = Res.mk B x') : x' = x := by
  obtain ⟨π, hπ, -, hfix, -⟩ := Res.exists_perm_of_mk_eq h ∅ (Finset.disjoint_empty_right _)
    (Finset.disjoint_empty_right _)
  rw [← hπ]
  exact smul_eq_of_fixes_supp fun a ha => hfix a ha (Finset.notMem_empty a)

omit [Infinite 𝔸] in
theorem Env.proof_triv_named (G : Finset 𝔸) : (Env.triv 𝔸 W).Named G where
  frame π _ _ := (NomSepAlg.smul_emp π).symm
  move _ _ _ _ _ _ h := h.elim
  made _ _ _ _ _ _ _ h := h.elim

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Env.proof_triv_supports (s : Set 𝔸) (q : (Env.triv 𝔸 W).Q) : Supports s q := fun _ _ => rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Env.proof_triv_fits (h : W) (q : (Env.triv 𝔸 W).Q) : (Env.triv 𝔸 W).Fits h q :=
  ⟨h, join_emp h⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem _root_.SSA.Nom.FinPerm.proof_conj_fixes {π σ : FinPerm 𝔸} {s : Finset 𝔸}
    (hσ : ∀ a ∈ s, σ a = a) : ∀ a ∈ s.map π.toEmbedding, (π * σ * π⁻¹) a = a := by
  intro a ha
  rw [FinPerm.mem_map] at ha
  rw [FinPerm.mul_apply, FinPerm.mul_apply, hσ _ ha, FinPerm.apply_inv_self]

namespace Env

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {π : FinPerm 𝔸}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_supports_twist {s : Finset 𝔸} {q : E.Q} :
    @Supports 𝔸 (E.twist π).Q _ (↑s : Set 𝔸) q ↔
      Supports (↑(s.map π.toEmbedding) : Set 𝔸) q := by
  constructor
  · intro h τ hτ
    have h1 := h (π⁻¹ * τ * π) fun a ha => by
      rw [FinPerm.mul_apply, FinPerm.mul_apply, hτ (π a) (Finset.mem_coe.2 (by
        rw [FinPerm.mem_map, FinPerm.inv_apply_self]; exact Finset.mem_coe.1 ha)),
        FinPerm.inv_apply_self]
    change (π * (π⁻¹ * τ * π) * π⁻¹) • q = q at h1
    have e : π * (π⁻¹ * τ * π) * π⁻¹ = τ := by simp [mul_assoc]
    rwa [e] at h1
  · intro h σ hσ
    exact h (π * σ * π⁻¹) fun a ha =>
      FinPerm.proof_conj_fixes (fun b hb => hσ b (Finset.mem_coe.2 hb)) a (Finset.mem_coe.1 ha)

omit [Infinite 𝔸] in
theorem Named.proof_twist {D : Finset 𝔸} (hN : E.Named D) (π : FinPerm 𝔸) :
    (E.twist π).Named (D.map π⁻¹.toEmbedding) := by
  have fix : ∀ σ : FinPerm 𝔸, (∀ a ∈ D.map π⁻¹.toEmbedding, σ a = a) →
      ∀ a ∈ D, (π * σ * π⁻¹) a = a := fun σ hσ a ha =>
    FinPerm.proof_conj_fixes hσ a (by rwa [FinPerm.map_inv_map])
  refine ⟨fun σ hσ q => ?_, fun σ hσ q N acc q' hm => ?_, fun s q N acc q' hs hq hm => ?_⟩
  · change π⁻¹ • E.frame ((π * σ * π⁻¹) • (show E.Q from q)) = σ • (π⁻¹ • E.frame q)
    rw [hN.frame _ (fix σ hσ), ← mul_smul, ← mul_smul]
    congr 1
    simp [mul_assoc]
  · have := hN.move _ (fix σ hσ) q _ acc q' hm
    have e : (N.map σ.toEmbedding).map π.toEmbedding =
        (N.map π.toEmbedding).map (π * σ * π⁻¹).toEmbedding := by
      ext a
      simp only [FinPerm.mem_map, mul_inv_rev, inv_inv, FinPerm.mul_apply,
        FinPerm.inv_apply_self]
    change E.move ((π * σ * π⁻¹) • (show E.Q from q)) ((N.map σ.toEmbedding).map π.toEmbedding)
      acc ((π * σ * π⁻¹) • (show E.Q from q'))
    rw [e]
    exact this
  · have hD : D ⊆ s.map π.toEmbedding := fun a ha => by
      rw [FinPerm.mem_map]
      exact hs (by rw [FinPerm.mem_map, inv_inv, FinPerm.apply_inv_self]; exact ha)
    have := hN.made (s.map π.toEmbedding) q (N.map π.toEmbedding) acc q' hD (proof_supports_twist.1 hq) hm
    rw [← Finset.map_union] at this
    exact (proof_supports_twist (E := E) (π := π)).2 this

end Env

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

section Plain

variable {E : Env 𝔸 W}

theorem AExits.proof_change {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    ∀ {D' : Finset 𝔸}, Disjoint (B ∪ N) D' → M.AExits E D' c h q B N x h' q'' := by
  induction e with
  | ret D x h q => exact fun _ => AExits.ret _ _ _ _
  | @step D c c' h h' w w' h'' q q'' B B' N x hj hs hj' _ e ih =>
    intro D' hd
    have h1 := e.disjoint
    have h2 := e.names_disjoint
    refine AExits.step hj hs hj' ?_ (ih ?_)
    · simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind
    · simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind
  | @move D c h w h'' q q' q'' B N N' x acc hm hj _ hdh e ih =>
    intro D' hd
    have h1 := e.disjoint
    have h2 := e.names_disjoint
    refine AExits.move hm hj ?_ hdh (ih ?_)
    · simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind
    · simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind

theorem ARuns.proof_names_disjoint {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') : Disjoint N D := by
  induction r with
  | refl D c h q => exact Finset.disjoint_empty_left _
  | step _ _ _ _ _ ih => exact ih.mono_right Finset.subset_union_left
  | move _ _ hd _ _ ih =>
    rw [Finset.disjoint_union_left]
    exact ⟨hd, ih.mono_right Finset.subset_union_left⟩

theorem ARuns.proof_disjoint {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') : Disjoint B (D ∪ N) := by
  induction r with
  | refl D c h q => exact Finset.disjoint_empty_left _
  | step _ _ _ hd r ih =>
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_union_right.2 ⟨hd, ?_⟩, ih.mono_right ?_⟩
    · exact (r.proof_names_disjoint.mono_right Finset.subset_union_right).symm
    · exact Finset.union_subset_union_left Finset.subset_union_left
  | move _ _ _ _ _ ih =>
    refine ih.mono_right ?_
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto

theorem ARuns.proof_change {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    ∀ {D' : Finset 𝔸}, Disjoint (B ∪ N) D' → M.ARuns E D' c h q B N c' h' q' := by
  induction r with
  | refl D c h q => exact fun _ => ARuns.refl _ _ _ _
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' _ r ih =>
    intro D' hd
    have h1 := r.proof_disjoint
    have h2 := r.proof_names_disjoint
    refine ARuns.step hj hs hj' ?_ (ih ?_)
    · simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind
    · simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind
  | @move D c c'' h w h'' q q' q'' B N N' acc hm hj _ hdh r ih =>
    intro D' hd
    have h1 := r.proof_disjoint
    have h2 := r.proof_names_disjoint
    refine ARuns.move hm hj ?_ hdh (ih ?_)
    · simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind
    · simp only [Finset.disjoint_left, Finset.mem_union] at *
      grind

theorem ARuns.proof_anti {D D' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') (hD : D' ⊆ D) :
    M.ARuns E D' c h q B N c' h' q' :=
  r.proof_change ((Finset.disjoint_union_left.2
    ⟨r.proof_disjoint.mono_right Finset.subset_union_left, r.proof_names_disjoint⟩).mono_right hD)

theorem ADiv.proof_anti {D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hd : M.ADiv E D c h q) (hD : D' ⊆ D) : M.ADiv E D' c h q := by
  refine ADiv.coind (fun D' c h q => ∃ D, D' ⊆ D ∧ M.ADiv E D c h q) ⟨D, hD, hd⟩ ?_
  rintro D' c h q ⟨D, hD, hd⟩
  rcases hd.unfold with h0 | ⟨w, B, c', w', h', hj, hs, hj', hdis, hd'⟩
  · exact Or.inl h0
  · exact Or.inr ⟨w, B, c', w', h', hj, hs, hj', hdis.mono_right hD, D ∪ B,
      Finset.union_subset_union_left hD, hd'⟩

theorem ACovers.proof_anti {D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q}
    (hc : M.ACovers E D c h q q') (hD : D' ⊆ D) : M.ACovers E D' c h q q' := by
  obtain ⟨B, N, c₁, h₁, r⟩ := aCovers_iff.1 hc
  exact (r.proof_anti hD).covers

theorem ADivAt.proof_anti {D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q}
    (hd : M.ADivAt E D c h q q') (hD : D' ⊆ D) : M.ADivAt E D' c h q q' := by
  obtain ⟨B, N, c₁, h₁, r, hd'⟩ := aDivAt_iff.1 hd
  exact (r.proof_anti hD).divAt
    (hd'.proof_anti (Finset.union_subset_union_left (Finset.union_subset_union_left hD)))

theorem AExits.proof_of_ret {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {z z' : X}
    (r : M.AExits E D (Tree.ret z : Tree S.R X) h q B N z' h' q'') :
    B = ∅ ∧ z' = z ∧ h' = h := by
  generalize ht : (Tree.ret z : Tree S.R X) = t at r
  induction r with
  | ret D x h q => exact ⟨rfl, (Tree.ret_inj ht).symm, rfl⟩
  | step _ hs _ _ _ _ =>
    subst ht
    exact (M.not_step_ret hs).elim
  | move _ _ _ _ _ ih => exact ih ht

theorem AExits.proof_not_bot {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x : X} :
    ¬ M.AExits E D (⊥ : Tree S.R X) h q B N x h' q'' := by
  intro e
  generalize ht : (⊥ : Tree S.R X) = t at e
  induction e with
  | ret D x h q => exact Tree.bot_ne_ret x ht
  | step _ hs _ _ _ _ =>
    subst ht
    exact M.not_step_bot hs
  | move _ _ _ _ _ ih => exact ih ht

theorem AExitsTo.proof_anti {D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q q'' : E.Q} {N : Finset 𝔸}
    {o : Res 𝔸 (X × W)} (ho : M.AExitsTo E D c h q N q'' o) (hD : D' ⊆ D) :
    M.AExitsTo E D' c h q N q'' o := by
  obtain ⟨B, x, h', e, rfl⟩ := ho
  exact ⟨B, x, h', e.proof_change ((Finset.disjoint_union_left.2
    ⟨e.disjoint.mono_right Finset.subset_union_left, e.names_disjoint⟩).mono_right hD), rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem _root_.SSA.Env.Fits.proof_transport {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q) (ρ : FinPerm 𝔸)
    (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q) {h : W} {q : E₁.Q} (h₁ : E₁.Fits h q) :
    E₂.Fits (ρ • h) (φ q) := by
  obtain ⟨w, hj⟩ := h₁
  exact ⟨ρ • w, by rw [hf]; exact NomSepAlg.join_smul ρ hj⟩

theorem AExits.proof_transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E₁.Q} {B N : Finset 𝔸} {x : X}
    (e : M.AExits E₁ D c h q B N x h' q'') :
    M.AExits E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (B.map ρ.toEmbedding)
      (N.map ρ.toEmbedding) (ρ • x) (ρ • h') (φ q'') := by
  induction e with
  | ret D x h q =>
    rw [Tree.smul_ret, Finset.map_empty]
    exact AExits.ret _ _ _ _
  | @step D c c' h h' w w' h'' q q'' B B' N x hj hs hj' hd _ ih =>
    rw [Finset.map_union]
    have hj₁ := NomSepAlg.join_smul ρ hj
    have hj₂ := NomSepAlg.join_smul ρ hj'
    rw [← hf] at hj₁ hj₂
    rw [Finset.map_union] at ih
    exact AExits.step hj₁ (hs.smul hE ρ) hj₂ ((Finset.disjoint_map _).2 hd) ih
  | @move D c h w h'' q q' q'' B N N' x acc hm' hj hd hdh _ ih =>
    rw [Finset.map_union]
    have hj₁ := NomSepAlg.join_smul ρ hj
    rw [← hf] at hj₁
    rw [Finset.map_union] at ih
    refine AExits.move (hm _ _ _ _ hm') hj₁ ((Finset.disjoint_map _).2 hd) ?_ ih
    rw [← map_supp]
    exact (Finset.disjoint_map _).2 hdh

theorem AExitsTo.proof_transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q'' : E₁.Q} {N : Finset 𝔸} {o : Res 𝔸 (X × W)}
    (ho : M.AExitsTo E₁ D c h q N q'' o) :
    M.AExitsTo E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (N.map ρ.toEmbedding) (φ q'')
      (ρ • o) := by
  obtain ⟨B, x, h', e, rfl⟩ := ho
  exact ⟨_, _, _, e.proof_transport hE φ ρ hf hm, rfl⟩

theorem ARuns.proof_transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E₁.Q} {B N : Finset 𝔸}
    (r : M.ARuns E₁ D c h q B N c' h' q') :
    M.ARuns E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (B.map ρ.toEmbedding)
      (N.map ρ.toEmbedding) (ρ • c') (ρ • h') (φ q') := by
  induction r with
  | refl D c h q =>
    rw [Finset.map_empty]
    exact ARuns.refl _ _ _ _
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' hd _ ih =>
    rw [Finset.map_union]
    have hj₁ := NomSepAlg.join_smul ρ hj
    have hj₂ := NomSepAlg.join_smul ρ hj'
    rw [← hf] at hj₁ hj₂
    rw [Finset.map_union] at ih
    exact ARuns.step hj₁ (hs.smul hE ρ) hj₂ ((Finset.disjoint_map _).2 hd) ih
  | @move D c c'' h w h'' q q' q'' B N N' acc hm' hj hd hdh _ ih =>
    rw [Finset.map_union]
    have hj₁ := NomSepAlg.join_smul ρ hj
    rw [← hf] at hj₁
    rw [Finset.map_union] at ih
    refine ARuns.move (hm _ _ _ _ hm') hj₁ ((Finset.disjoint_map _).2 hd) ?_ ih
    rw [← map_supp]
    exact (Finset.disjoint_map _).2 hdh

theorem ADiv.proof_transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E₁.Q}
    (hd : M.ADiv E₁ D c h q) : M.ADiv E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) := by
  refine ADiv.coind (fun D₁ c₁ h₁ q₁ => ∃ D c h q, D₁ = D.map ρ.toEmbedding ∧ c₁ = ρ • c ∧
    h₁ = ρ • h ∧ q₁ = φ q ∧ M.ADiv E₁ D c h q) ⟨D, c, h, q, rfl, rfl, rfl, rfl, hd⟩ ?_
  rintro _ _ _ _ ⟨D, c, h, q, rfl, rfl, rfl, rfl, hd⟩
  rcases hd.unfold with h0 | ⟨w, B, c', w', h', hj, hs, hj', hdis, hd'⟩
  · left
    rw [h0, Tree.smul_bot]
  · have hj₁ := NomSepAlg.join_smul ρ hj
    have hj₂ := NomSepAlg.join_smul ρ hj'
    rw [← hf] at hj₁ hj₂
    exact Or.inr ⟨ρ • w, B.map ρ.toEmbedding, ρ • c', ρ • w', ρ • h', hj₁,
      hs.smul hE ρ, hj₂, (Finset.disjoint_map _).2 hdis, D ∪ B, c', h', q,
      (Finset.map_union _ _).symm, rfl, rfl, rfl, hd'⟩

theorem proof_asys_transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q')) :
    Sys.Sim (M.asys (X := X) E₁) (M.asys E₂)
      (fun s s' => s' = (s.1.map ρ.toEmbedding, ρ • s.2.1, ρ • s.2.2.1, φ s.2.2.2)) where
  step := by
    rintro ⟨D, c, h, q⟩ _ ⟨D', c', h', q'⟩ rfl hs
    obtain ⟨w, B, w', hj, hst, hj', hd, rfl, rfl⟩ := asys_step_iff.1 hs
    have hj₁ := NomSepAlg.join_smul ρ hj
    have hj₂ := NomSepAlg.join_smul ρ hj'
    rw [← hf] at hj₁ hj₂
    exact ⟨_, (asys_step_iff (M := M)).2 ⟨ρ • w, B.map ρ.toEmbedding, ρ • w', hj₁,
      hst.smul hE ρ, hj₂, (Finset.disjoint_map _).2 hd, Finset.map_union _ _, rfl⟩, rfl⟩
  move := by
    rintro ⟨D, c, h, q⟩ _ acc ⟨D', c', h', q'⟩ rfl hmv₀
    obtain ⟨N, w, hmv, hj, hd, hdh, rfl, rfl, rfl⟩ := asys_move_iff.1 hmv₀
    have hj₁ := NomSepAlg.join_smul ρ hj
    rw [← hf] at hj₁
    refine ⟨acc, _, (asys_move_iff (M := M)).2 ⟨N.map ρ.toEmbedding, ρ • w, hm _ _ _ _ hmv, hj₁,
      (Finset.disjoint_map _).2 hd, ?_, Finset.map_union _ _, rfl, rfl⟩, fun h => h, rfl⟩
    rw [← map_supp]
    exact (Finset.disjoint_map _).2 hdh
  bot := by
    rintro ⟨D, c, h, q⟩ _ rfl hb
    change ρ • c = ⊥
    rw [show c = ⊥ from hb, Tree.smul_bot]

theorem ACovers.proof_transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E₁.Q} (hc : M.ACovers E₁ D c h q q') :
    M.ACovers E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (φ q') := by
  obtain ⟨D', c', h', r⟩ := hc
  obtain ⟨_, r', rfl⟩ := (proof_asys_transport hE φ ρ hf hm).reach rfl r
  exact ⟨_, _, _, r'⟩

theorem ADivAt.proof_transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E₁.Q} (hd : M.ADivAt E₁ D c h q q') :
    M.ADivAt E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (φ q') := by
  obtain ⟨D', c', h', r, hd'⟩ := hd
  obtain ⟨_, r', rfl⟩ := (proof_asys_transport hE φ ρ hf hm).reach rfl r
  exact ⟨_, _, _, r', hd'.proof_transport hE φ ρ hf⟩

theorem AInfs.proof_transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E₁.Q} (hi : M.AInfs E₁ D c h q) :
    M.AInfs E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) :=
  (proof_asys_transport hE φ ρ hf hm).inf (v := (D.map ρ.toEmbedding, ρ • c, ρ • h, φ q)) rfl hi

theorem AExits.proof_exits_triv {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : (Env.triv 𝔸 W).Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits (Env.triv 𝔸 W) D c h q B N x h' q'') :
    M.Exits c h B x h' ∧ N = ∅ := by
  induction e with
  | ret D x h q => exact ⟨Exits.ret x h, rfl⟩
  | @step D c c' h h' w w' h'' q q'' B B' N x hj hs hj' _ _ ih =>
    obtain rfl : w = h := join_func hj (join_emp h)
    obtain rfl : w' = h' := join_func hj' (join_emp h')
    exact ⟨Exits.step hs ih.1, ih.2⟩
  | move hm _ _ _ _ _ => exact hm.elim

theorem ExitsAv.proof_along_triv {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (e : M.ExitsAv D c w B x w') :
    M.AExits (Env.triv 𝔸 W) D c w PUnit.unit B ∅ x w' PUnit.unit := by
  induction e with
  | ret D x w => exact AExits.ret _ _ _ _
  | @step D c c' w w' w'' B N B' x hs hd _ ih =>
    refine AExits.step (join_emp w) hs.step (join_emp w') hd (ih.proof_change ?_)
    have h1 := ih.disjoint
    have h2 := hs.subset
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.subset_iff] at *
    grind

theorem ARuns.proof_of_still {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.still.Q}
    {B N : Finset 𝔸} (r : M.ARuns E.still D c h q B N c' h' q') :
    M.ARuns E D c h q B N c' h' q' := by
  induction r with
  | refl D c h q => exact ARuns.refl (E := E) D c h q
  | step hj hs hj' hd _ ih => exact ARuns.step (E := E) hj hs hj' hd ih
  | move hm => exact hm.elim

theorem ARuns.proof_still_state {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.still.Q}
    {B N : Finset 𝔸} (r : M.ARuns E.still D c h q B N c' h' q') : q' = q ∧ N = ∅ := by
  induction r with
  | refl D c h q => exact ⟨rfl, rfl⟩
  | step _ _ _ _ _ ih => exact ih
  | move hm => exact hm.elim

theorem ARuns.proof_div {D : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.still.Q}
    {B₁ N₁ : Finset 𝔸} (r₁ : M.ARuns E.still D c h q B₁ N₁ c₁ h₁ q₁) :
    M.ADiv E (D ∪ B₁ ∪ N₁) c₁ h₁ q₁ → M.ADiv E D c h q := by
  induction r₁ with
  | refl D c h q =>
    intro hdiv
    rwa [Finset.union_empty, Finset.union_empty] at hdiv
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' hdis _ ih =>
    intro hdiv
    refine ADiv.step (E := E) hj hs hj' hdis (ih ?_)
    rwa [← Finset.union_assoc D] at hdiv
  | move hm => exact hm.elim

end Plain

section Runs

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

theorem AExits.proof_known (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {c : Tree S.R X} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x : X}
    (e : M.AExits E D c h q B N x h' q'') :
    ∀ {G : Finset 𝔸}, AKnown E G c h q → AKnown E (G ∪ B ∪ N) (Tree.ret x : Tree S.R X) h' q'' := by
  induction e with
  | ret D x h q =>
    intro G k
    rwa [Finset.union_empty, Finset.union_empty]
  | @step D c c' h h' w w' h'' q q'' B B' N x hj hs hj' _ _ ih =>
    intro G k
    have := ih (k.proof_step hI hW hj hs hj')
    rwa [Finset.union_assoc G] at this
  | @move D c h w h'' q q' q'' B N N' x acc hm _ _ _ _ ih =>
    intro G k
    have := ih (k.proof_move hm)
    have e : G ∪ B ∪ (N ∪ N') = G ∪ N ∪ B ∪ N' := by grind
    rwa [e]

theorem ARuns.proof_known (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {c c' : Tree S.R X} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    (r : M.ARuns E D c h q B N c' h' q') :
    ∀ {G : Finset 𝔸}, AKnown E G c h q → AKnown E (G ∪ B ∪ N) c' h' q' := by
  induction r with
  | refl D c h q =>
    intro G k
    rwa [Finset.union_empty, Finset.union_empty]
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' _ _ ih =>
    intro G k
    have := ih (k.proof_step hI hW hj hs hj')
    rwa [Finset.union_assoc G] at this
  | @move D c c'' h w h'' q q' q'' B N N' acc hm _ _ _ _ ih =>
    intro G k
    have := ih (k.proof_move hm)
    have e : G ∪ B ∪ (N ∪ N') = G ∪ N ∪ B ∪ N' := by grind
    rwa [e]

theorem AExits.proof_state_supports {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    ∀ {G : Finset 𝔸}, E.Named G → Supports (↑G : Set 𝔸) q →
      Supports (↑(G ∪ N) : Set 𝔸) q'' := by
  induction e with
  | ret D x h q =>
    intro G _ hq
    rwa [Finset.union_empty]
  | step _ _ _ _ _ ih => exact fun hN hq => ih hN hq
  | @move D c h w h'' q q' q'' B N N' x acc hm _ _ _ _ ih =>
    intro G hN hq
    have := ih (hN.mono Finset.subset_union_left) (hN.made G q N acc q' subset_rfl hq hm)
    rwa [Finset.union_assoc] at this

theorem AExits.proof_smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    M.AExits E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (B.map π.toEmbedding)
      (N.map π.toEmbedding) (π • x) (π • h') (π • q'') :=
  e.proof_transport hE (π • ·) π (hN.frame π hπ) (hN.move π hπ)

theorem AExitsTo.proof_smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q'' : E.Q}
    {N : Finset 𝔸} {o : Res 𝔸 (X × W)} (ho : M.AExitsTo E D c h q N q'' o) :
    M.AExitsTo E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (N.map π.toEmbedding) (π • q'')
      (π • o) :=
  ho.proof_transport hE (π • ·) π (hN.frame π hπ) (hN.move π hπ)

theorem AExits.proof_rename (hE : M.Equivariant) {G D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (k : AKnown E G c h q) (hG : G ⊆ D)
    (e : M.AExits E D c h q B N x h' q'') (D' : Finset 𝔸) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧
      M.AExits E D' c h q (B.map π.toEmbedding) (N.map π.toEmbedding) (π • x) (π • h')
        (π • q'') := by
  have hBN : Disjoint (B ∪ N) G := by
    have h1 := e.disjoint
    have h2 := e.names_disjoint
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.subset_iff] at *
    grind
  obtain ⟨π, hπG, hπD⟩ := exists_fresh_perm (B ∪ N) G D' hBN
  have e' := e.proof_smul hE k.env hπG
  rw [k.tree π (fun a ha => hπG a (Finset.mem_coe.1 ha)),
    smul_eq_of_fixes_supp (fun a ha => hπG a (k.part ha)),
    k.state π (fun a ha => hπG a (Finset.mem_coe.1 ha))] at e'
  rw [Finset.map_union] at hπD
  exact ⟨π, hπG, e'.proof_change hπD⟩

theorem ARuns.proof_smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    M.ARuns E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (B.map π.toEmbedding)
      (N.map π.toEmbedding) (π • c') (π • h') (π • q') :=
  r.proof_transport hE (π • ·) π (hN.frame π hπ) (hN.move π hπ)

theorem ARuns.proof_rename_of (hE : M.Equivariant) {G D D' : Finset 𝔸} {c c' : Tree S.R X}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (k : AKnown E G c h q) {π : FinPerm 𝔸}
    (hπG : ∀ a ∈ G, π a = a) (hπD : Disjoint ((B ∪ N).map π.toEmbedding) D')
    (r : M.ARuns E D c h q B N c' h' q') :
    M.ARuns E D' c h q (B.map π.toEmbedding) (N.map π.toEmbedding) (π • c') (π • h')
      (π • q') := by
  have r' := r.proof_smul hE k.env hπG
  rw [k.tree π (fun a ha => hπG a (Finset.mem_coe.1 ha)),
    smul_eq_of_fixes_supp (fun a ha => hπG a (k.part ha)),
    k.state π (fun a ha => hπG a (Finset.mem_coe.1 ha))] at r'
  rw [Finset.map_union] at hπD
  exact r'.proof_change hπD

theorem ARuns.proof_rename (hE : M.Equivariant) {G D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W}
    {q q' : E.Q} {B N : Finset 𝔸} (k : AKnown E G c h q) (hG : G ⊆ D)
    (r : M.ARuns E D c h q B N c' h' q') (D' : Finset 𝔸) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧
      M.ARuns E D' c h q (B.map π.toEmbedding) (N.map π.toEmbedding) (π • c') (π • h')
        (π • q') := by
  have hBN : Disjoint (B ∪ N) G := by
    have h1 := r.proof_disjoint
    have h2 := r.proof_names_disjoint
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.subset_iff] at *
    grind
  obtain ⟨π, hπG, hπD⟩ := exists_fresh_perm (B ∪ N) G D' hBN
  exact ⟨π, hπG, r.proof_rename_of hE k hπG hπD⟩

theorem ADiv.proof_smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hd : M.ADiv E D c h q) : M.ADiv E (D.map π.toEmbedding) (π • c) (π • h) (π • q) :=
  hd.proof_transport hE (π • ·) π (hN.frame π hπ)

theorem ACovers.proof_smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q}
    (hc : M.ACovers E D c h q q') :
    M.ACovers E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (π • q') :=
  hc.proof_transport hE (π • ·) π (hN.frame π hπ) (hN.move π hπ)

theorem ADivAt.proof_smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q}
    (hd : M.ADivAt E D c h q q') :
    M.ADivAt E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (π • q') :=
  hd.proof_transport hE (π • ·) π (hN.frame π hπ) (hN.move π hπ)

theorem AInfs.proof_smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hi : M.AInfs E D c h q) : M.AInfs E (D.map π.toEmbedding) (π • c) (π • h) (π • q) :=
  hi.proof_transport hE (π • ·) π (hN.frame π hπ) (hN.move π hπ)

theorem ADiv.proof_change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {G D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} (k : AKnown E G c h q) (hG : G ⊆ D)
    (hG' : G ⊆ D') (hd : M.ADiv E D c h q) : M.ADiv E D' c h q := by
  refine ADiv.coind (fun D' c h q => ∃ G D, AKnown E G c h q ∧ G ⊆ D ∧ G ⊆ D' ∧
    M.ADiv E D c h q) ⟨G, D, k, hG, hG', hd⟩ ?_
  rintro D' c h q ⟨G, D, k, hG, hG', hd⟩
  rcases hd.unfold with h0 | ⟨w, B, c', w', h', hj, hs, hj', hdis, hd'⟩
  · exact Or.inl h0
  · obtain ⟨ρ, hρG, hρD⟩ := exists_fresh_perm B G D' (hdis.mono_right hG)
    have hc : ρ • c = c := k.tree ρ fun a ha => hρG a (Finset.mem_coe.1 ha)
    have hh : ρ • h = h := smul_eq_of_fixes_supp fun a ha => hρG a (k.part ha)
    have hq : ρ • q = q := k.state ρ fun a ha => hρG a (Finset.mem_coe.1 ha)
    have hf : ρ • E.frame q = E.frame q := by rw [← k.env.frame ρ hρG, hq]
    have hw : ρ • w = w := by
      have := NomSepAlg.join_smul ρ hj
      rw [hh, hf] at this
      exact join_func this hj
    have hs' := hs.smul hE ρ
    rw [hc, hw] at hs'
    have hj'' := NomSepAlg.join_smul ρ hj'
    rw [hf] at hj''
    have hd'' := hd'.proof_smul hE k.env hρG
    rw [hq] at hd''
    refine Or.inr ⟨w, B.map ρ.toEmbedding, ρ • c', ρ • w', ρ • h', hj, hs', hj'',
      hρD, G ∪ B.map ρ.toEmbedding, (D ∪ B).map ρ.toEmbedding, k.proof_step hI hW hj hs' hj'', ?_,
      Finset.union_subset_union_left hG', hd''⟩
    rw [Finset.map_union]
    exact Finset.union_subset_union_left (FinPerm.subset_map_of_fixes hρG hG)

theorem AInfs.proof_change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {G D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} (k : AKnown E G c h q) (hG : G ⊆ D)
    (hG' : G ⊆ D') (hi : M.AInfs E D c h q) : M.AInfs E D' c h q := by
  refine AInfs.coind (fun D' c h q => ∃ G D, AKnown E G c h q ∧ G ⊆ D ∧ G ⊆ D' ∧
    M.AInfs E D c h q) ⟨G, D, k, hG, hG', hi⟩ ?_
  rintro D' c h q ⟨G, D, k, hG, hG', hi⟩
  obtain ⟨B, N, c₁, h₁, q₁, N₀, q₂, w, r, hmv, hj, hd, hdh, hi'⟩ := hi.unfold
  have hBN : Disjoint (B ∪ N ∪ N₀) G := by
    have h1 := r.proof_disjoint
    have h2 := r.proof_names_disjoint
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.subset_iff] at *
    grind
  obtain ⟨π, hπG, hπD⟩ := exists_fresh_perm (B ∪ N ∪ N₀) G D' hBN
  rw [Finset.map_union] at hπD
  have r' := r.proof_rename_of hE k hπG (Finset.disjoint_union_left.1 hπD).1
  have hmv' := k.env.move π hπG _ _ _ _ hmv
  have hj' := NomSepAlg.join_smul π hj
  rw [← k.env.frame π hπG] at hj'
  have hdh' : Disjoint (N₀.map π.toEmbedding) (supp (π • h₁)) := by
    rw [← map_supp]
    exact (Finset.disjoint_map _).2 hdh
  have hd' : Disjoint (N₀.map π.toEmbedding)
      (D' ∪ B.map π.toEmbedding ∪ N.map π.toEmbedding) := by
    have h1 := (Finset.disjoint_map π.toEmbedding).2 hd
    have h2 := (Finset.disjoint_union_left.1 hπD).2
    rw [Finset.map_union, Finset.map_union] at h1
    simp only [Finset.disjoint_left, Finset.mem_union] at *
    grind
  have k₂ := (r'.proof_known hI hW k).proof_move hmv'
  have hi'' := hi'.proof_smul hE k.env hπG
  refine ⟨_, _, _, _, _, _, _, _, r', hmv', hj', hd', hdh', _, _, k₂, ?_, ?_, hi''⟩
  · have := FinPerm.subset_map_of_fixes hπG hG
    simp only [Finset.map_union]
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    grind
  · intro a ha
    simp only [Finset.mem_union] at ha ⊢
    grind

theorem ACovers.proof_back (hE : M.Equivariant) {D D₁ : Finset 𝔸} (hN : E.Named D) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ D, π a = a) (hD : D ⊆ D₁) {c : Tree S.R X} (hc : Supports (↑D : Set 𝔸) c)
    {h : W} (hh : supp h ⊆ D) {q q' : E.Q} (hq : Supports (↑D : Set 𝔸) q)
    (h1 : M.ACovers E D₁ c h q (π • q')) : M.ACovers E D c h q q' := by
  have hπ' : ∀ a ∈ D, π⁻¹ a = a :=
    fixes_inv (s := (↑D : Set 𝔸)) (fun a ha => hπ a (Finset.mem_coe.1 ha))
  have h2 := h1.proof_smul hE hN hπ'
  rw [hc π⁻¹ (fun a ha => hπ' a (Finset.mem_coe.1 ha)),
    smul_eq_of_fixes_supp (fun a ha => hπ' a (hh ha)),
    hq π⁻¹ (fun a ha => hπ' a (Finset.mem_coe.1 ha)), inv_smul_smul] at h2
  exact h2.proof_anti (FinPerm.subset_map_of_fixes hπ' hD)

theorem ADivAt.proof_back (hE : M.Equivariant) {D D₁ : Finset 𝔸} (hN : E.Named D) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ D, π a = a) (hD : D ⊆ D₁) {c : Tree S.R X} (hc : Supports (↑D : Set 𝔸) c)
    {h : W} (hh : supp h ⊆ D) {q q' : E.Q} (hq : Supports (↑D : Set 𝔸) q)
    (h1 : M.ADivAt E D₁ c h q (π • q')) : M.ADivAt E D c h q q' := by
  have hπ' : ∀ a ∈ D, π⁻¹ a = a :=
    fixes_inv (s := (↑D : Set 𝔸)) (fun a ha => hπ a (Finset.mem_coe.1 ha))
  have h2 := h1.proof_smul hE hN hπ'
  rw [hc π⁻¹ (fun a ha => hπ' a (Finset.mem_coe.1 ha)),
    smul_eq_of_fixes_supp (fun a ha => hπ' a (hh ha)),
    hq π⁻¹ (fun a ha => hπ' a (Finset.mem_coe.1 ha)), inv_smul_smul] at h2
  exact h2.proof_anti (FinPerm.subset_map_of_fixes hπ' hD)

theorem ARuns.proof_divAt_change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {G D D' : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸}
    (k : AKnown E G c h q) (hG : G ⊆ D) (hG' : G ⊆ D')
    (r : M.ARuns E D c h q B N c₁ h₁ q₁) (hd : M.ADiv E (D ∪ B ∪ N) c₁ h₁ q₁) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧ M.ADivAt E D' c h q (π • q₁) := by
  obtain ⟨π, hπ, r'⟩ := r.proof_rename hE k hG D'
  have hd' := hd.proof_smul hE k.env hπ
  refine ⟨π, hπ, r'.divAt (ADiv.proof_change hE hI hW (r'.proof_known hI hW k) ?_ ?_ hd')⟩
  · have := FinPerm.subset_map_of_fixes hπ hG
    simp only [Finset.map_union]
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    grind
  · intro a ha
    simp only [Finset.mem_union] at ha ⊢
    grind

theorem AExitsTo.proof_exact (hE : M.Equivariant) {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (k : AKnown E D c h q) (hB : Disjoint B (D ∪ N))
    (F : Finset 𝔸) (ho : M.AExitsTo E D c h q N q'' (Res.mk B (x, h'))) :
    ∃ B', M.AExits E D c h q B' N x h' q'' ∧ (∀ a ∈ supp (𝔸 := 𝔸) (x, h'), (a ∈ B' ↔ a ∈ B)) ∧
      Disjoint (B' \ supp (𝔸 := 𝔸) (x, h')) F := by
  obtain ⟨B₀, x₀, h₀, e, heq⟩ := ho
  obtain ⟨π, hπ, hF, -, hmem⟩ := Res.exists_perm_of_mk_eq heq (D ∪ N) hB e.disjoint
  have hx₀ : π • x = x₀ := congrArg Prod.fst hπ
  have hh₀ : π • h' = h₀ := congrArg Prod.snd hπ
  -- a permutation that fixes `D` and `N` fixes the first configuration and the last state
  have fix : ∀ ρ : FinPerm 𝔸, (∀ a ∈ D ∪ N, ρ a = a) →
      D.map ρ.toEmbedding = D ∧ N.map ρ.toEmbedding = N ∧ ρ • c = c ∧ ρ • h = h ∧ ρ • q = q ∧
        ρ • q'' = q'' := fun ρ hρ =>
    ⟨FinPerm.map_eq_of_fixes fun a ha => hρ a (Finset.mem_union_left _ ha),
      FinPerm.map_eq_of_fixes fun a ha => hρ a (Finset.mem_union_right _ ha),
      k.tree ρ fun a ha => hρ a (Finset.mem_union_left _ (Finset.mem_coe.1 ha)),
      smul_eq_of_fixes_supp fun a ha => hρ a (Finset.mem_union_left _ (k.part ha)),
      k.state ρ fun a ha => hρ a (Finset.mem_union_left _ (Finset.mem_coe.1 ha)),
      e.proof_state_supports k.env k.state ρ fun a ha => hρ a (Finset.mem_coe.1 ha)⟩
  -- the run, carried back along `π`
  have hπ' : ∀ a ∈ D ∪ N, π⁻¹ a = a :=
    fixes_inv (s := (↑(D ∪ N) : Set 𝔸)) (fun a ha => hF a (Finset.mem_coe.1 ha))
  have e₁ := e.proof_smul hE k.env (π := π⁻¹) fun a ha => hπ' a (Finset.mem_union_left _ ha)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fix π⁻¹ hπ'
  rw [f1, f2, f3, f4, f5, f6, ← hx₀, ← hh₀, inv_smul_smul, inv_smul_smul] at e₁
  have hrel : ∀ a ∈ supp (𝔸 := 𝔸) (x, h'), (a ∈ B₀.map π⁻¹.toEmbedding ↔ a ∈ B) := fun a ha => by
    rw [FinPerm.mem_map, inv_inv]
    exact (hmem a ha).symm
  -- the names that the result forgets, moved off `F`
  have hdis : Disjoint (B₀.map π⁻¹.toEmbedding \ supp (𝔸 := 𝔸) (x, h'))
      (D ∪ N ∪ supp (𝔸 := 𝔸) (x, h')) := by
    have h1 := e₁.disjoint
    simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_sdiff] at *
    grind
  obtain ⟨σ, hσfix, hσF⟩ := exists_fresh_perm _ _ F hdis
  have hσ : ∀ a ∈ D ∪ N, σ a = a := fun a ha => hσfix a (Finset.mem_union_left _ ha)
  have hσs : ∀ a ∈ supp (𝔸 := 𝔸) (x, h'), σ a = a :=
    fun a ha => hσfix a (Finset.mem_union_right _ ha)
  have e₂ := e₁.proof_smul hE k.env (π := σ) fun a ha => hσ a (Finset.mem_union_left _ ha)
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := fix σ hσ
  have hσx : σ • x = x := smul_eq_of_fixes_supp fun a ha =>
    hσs a (by rw [supp_prod]; exact Finset.mem_union_left _ ha)
  have hσh : σ • h' = h' := smul_eq_of_fixes_supp fun a ha =>
    hσs a (by rw [supp_prod]; exact Finset.mem_union_right _ ha)
  rw [g1, g2, g3, g4, g5, g6, hσx, hσh] at e₂
  have hσinv : ∀ a ∈ supp (𝔸 := 𝔸) (x, h'), σ⁻¹ a = a :=
    fixes_inv (s := (↑(supp (𝔸 := 𝔸) (x, h')) : Set 𝔸)) (fun a ha => hσs a (Finset.mem_coe.1 ha))
  refine ⟨_, e₂, fun a ha => ?_, ?_⟩
  · rw [FinPerm.mem_map, hσinv a ha]
    exact hrel a ha
  · rw [Finset.disjoint_left]
    intro a ha haF
    obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.1 ha
    rw [FinPerm.mem_map] at ha1
    have ha3 : σ⁻¹ a ∉ supp (𝔸 := 𝔸) (x, h') := fun hm => by
      have := hσs _ hm
      rw [FinPerm.apply_inv_self] at this
      exact ha2 (this ▸ hm)
    refine Finset.disjoint_left.1 hσF ?_ haF
    rw [FinPerm.mem_map]
    exact Finset.mem_sdiff.2 ⟨ha1, ha3⟩

end Runs

variable (M)

variable {M}

theorem AgreeNom.proof_symm {s : Finset 𝔸} {c c' : Tree S.R X} {h : W} (hag : M.AgreeNom s c c' h) :
    M.AgreeNom s c' c h :=
  ⟨fun E _ D q hs hN hq hf N q'' o => (hag.exits E D q hs hN hq hf N q'' o).symm,
    fun E _ D q hs hN hq hf q' => (hag.covers E D q hs hN hq hf q').symm,
    fun E _ D q hs hN hq hf q' => (hag.divAt E D q hs hN hq hf q').symm,
    fun E _ D q hs hN hq hf => (hag.infs E D q hs hN hq hf).symm⟩

theorem AgreeNom.proof_trans {s : Finset 𝔸} {c c' c'' : Tree S.R X} {h : W}
    (h₁ : M.AgreeNom s c c' h) (h₂ : M.AgreeNom s c' c'' h) : M.AgreeNom s c c'' h :=
  ⟨fun E _ D q hs hN hq hf N q'' o =>
      (h₁.exits E D q hs hN hq hf N q'' o).trans (h₂.exits E D q hs hN hq hf N q'' o),
    fun E _ D q hs hN hq hf q' =>
      (h₁.covers E D q hs hN hq hf q').trans (h₂.covers E D q hs hN hq hf q'),
    fun E _ D q hs hN hq hf q' =>
      (h₁.divAt E D q hs hN hq hf q').trans (h₂.divAt E D q hs hN hq hf q'),
    fun E _ D q hs hN hq hf => (h₁.infs E D q hs hN hq hf).trans (h₂.infs E D q hs hN hq hf)⟩

theorem AgreeNom.proof_mono {s s' : Finset 𝔸} {c c' : Tree S.R X} {h : W} (hag : M.AgreeNom s c c' h)
    (hs : s ⊆ s') : M.AgreeNom s' c c' h :=
  ⟨fun E _ D q hs' hN hq hf N q'' o => hag.exits E D q (hs.trans hs') hN hq hf N q'' o,
    fun E _ D q hs' hN hq hf q' => hag.covers E D q (hs.trans hs') hN hq hf q',
    fun E _ D q hs' hN hq hf q' => hag.divAt E D q (hs.trans hs') hN hq hf q',
    fun E _ D q hs' hN hq hf => hag.infs E D q (hs.trans hs') hN hq hf⟩

theorem AgreeAlong.proof_trans {c c' c'' : Tree S.R X} {h : W} (h₁ : M.AgreeAlong c c' h)
    (h₂ : M.AgreeAlong c' c'' h) : M.AgreeAlong c c'' h :=
  ⟨fun E D q hf N q'' o => (h₁.exits E D q hf N q'' o).trans (h₂.exits E D q hf N q'' o),
    fun E D q hf q' => (h₁.covers E D q hf q').trans (h₂.covers E D q hf q'),
    fun E D q hf q' => (h₁.divAt E D q hf q').trans (h₂.divAt E D q hf q'),
    fun E D q hf => (h₁.infs E D q hf).trans (h₂.infs E D q hf)⟩

theorem AgreeAlong.proof_agreeNom {c c' : Tree S.R X} {h : W} (hag : M.AgreeAlong c c' h)
    (s : Finset 𝔸) : M.AgreeNom s c c' h :=
  ⟨fun E _ D q _ _ _ hf N q'' o => hag.exits E D q hf N q'' o,
    fun E _ D q _ _ _ hf q' => hag.covers E D q hf q',
    fun E _ D q _ _ _ hf q' => hag.divAt E D q hf q',
    fun E _ D q _ _ _ hf => hag.infs E D q hf⟩

theorem AExit.proof_congr (hE : M.Equivariant) {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}
    (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) (hag : M.AgreeNom s c c' h) {x : X}
    {h' : W} (hx : M.AExit s c h x h') : M.AExit s c' h x h' := by
  obtain ⟨E, inst, D, q, B, N, q', hsD, hN, hq, hf, e⟩ := hx
  have k : AKnown E D c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
  obtain ⟨B', e', -, -⟩ := AExitsTo.proof_exact hE k e.disjoint ∅
    ((hag.exits E D q hsD hN hq hf N q' _).1 ⟨B, x, h', e, rfl⟩)
  exact ⟨E, inst, D, q, B', N, q', hsD, hN, hq, hf, e'⟩

theorem proof_agreeNom_iff {s : Finset 𝔸} {c c' : Tree S.R X} {h : W} :
    M.AgreeNom s c c' h ↔ M.RefNom s c c' h ∧ M.RefNom s c' c h :=
  ⟨fun hag => ⟨⟨fun E _ D q a b c f N q'' o => (hag.exits E D q a b c f N q'' o).1,
        fun E _ D q a b c f q' => (hag.covers E D q a b c f q').1,
        fun E _ D q a b c f q' => (hag.divAt E D q a b c f q').1,
        fun E _ D q a b c f => (hag.infs E D q a b c f).1⟩,
      ⟨fun E _ D q a b c f N q'' o => (hag.exits E D q a b c f N q'' o).2,
        fun E _ D q a b c f q' => (hag.covers E D q a b c f q').2,
        fun E _ D q a b c f q' => (hag.divAt E D q a b c f q').2,
        fun E _ D q a b c f => (hag.infs E D q a b c f).2⟩⟩,
    fun h => ⟨fun E _ D q a b c f N q'' o =>
        ⟨h.1.exits E D q a b c f N q'' o, h.2.exits E D q a b c f N q'' o⟩,
      fun E _ D q a b c f q' => ⟨h.1.covers E D q a b c f q', h.2.covers E D q a b c f q'⟩,
      fun E _ D q a b c f q' => ⟨h.1.divAt E D q a b c f q', h.2.divAt E D q a b c f q'⟩,
      fun E _ D q a b c f => ⟨h.1.infs E D q a b c f, h.2.infs E D q a b c f⟩⟩⟩

theorem RefNom.proof_trans {s : Finset 𝔸} {c c' c'' : Tree S.R X} {h : W} (h₁ : M.RefNom s c c' h)
    (h₂ : M.RefNom s c' c'' h) : M.RefNom s c c'' h :=
  ⟨fun E _ D q a b c f N q'' o ho =>
      h₂.exits E D q a b c f N q'' o (h₁.exits E D q a b c f N q'' o ho),
    fun E _ D q a b c f q' hc => h₂.covers E D q a b c f q' (h₁.covers E D q a b c f q' hc),
    fun E _ D q a b c f q' hd => h₂.divAt E D q a b c f q' (h₁.divAt E D q a b c f q' hd),
    fun E _ D q a b c f hi => h₂.infs E D q a b c f (h₁.infs E D q a b c f hi)⟩

theorem RefNom.proof_mono {s s' : Finset 𝔸} {c c' : Tree S.R X} {h : W} (href : M.RefNom s c c' h)
    (hs : s ⊆ s') : M.RefNom s' c c' h :=
  ⟨fun E _ D q hs' hN hq hf N q'' o => href.exits E D q (hs.trans hs') hN hq hf N q'' o,
    fun E _ D q hs' hN hq hf q' => href.covers E D q (hs.trans hs') hN hq hf q',
    fun E _ D q hs' hN hq hf q' => href.divAt E D q (hs.trans hs') hN hq hf q',
    fun E _ D q hs' hN hq hf => href.infs E D q (hs.trans hs') hN hq hf⟩

theorem RefNom.proof_forget (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸} {c c' : Tree S.R X} {h : W} (hc : Supports (↑s : Set 𝔸) c)
    (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) (href : M.RefNom s' c c' h) :
    M.RefNom s c c' h := by
  refine ⟨fun E _ D q hsD hN hq hf N q'' o ho => ?_, fun E _ D q hsD hN hq hf q' hcv => ?_,
    fun E _ D q hsD hN hq hf q' hdv => ?_, fun E _ D q hsD hN hq hf hi => ?_⟩
  all_goals
    have kn : AKnown E D c h q := ⟨hN, hc.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
    have kn' : AKnown E D c' h q := ⟨hN, hc'.mono (Finset.coe_subset.2 hsD), hh.trans hsD, hq⟩
    have hN' : E.Named (D ∪ s') := hN.mono Finset.subset_union_left
    have hq' : Supports (↑(D ∪ s') : Set 𝔸) q :=
      hq.mono (Finset.coe_subset.2 Finset.subset_union_left)
  · obtain ⟨B, x, h', e, rfl⟩ := ho
    obtain ⟨π, hπ, e'⟩ := e.proof_rename hE kn subset_rfl (D ∪ s')
    have ho' := href.exits E (D ∪ s') q Finset.subset_union_right hN' hq' hf _ _ _
      ⟨_, _, _, e', rfl⟩
    have hπ' : ∀ a ∈ D, π⁻¹ a = a :=
      fixes_inv (s := (↑D : Set 𝔸)) (fun a ha => hπ a (Finset.mem_coe.1 ha))
    have ho'' := ho'.proof_smul hE hN hπ'
    have e3 : π⁻¹ • Res.mk (B.map π.toEmbedding) (π • x, π • h') = Res.mk B (x, h') := by
      rw [Res.smul_mk, FinPerm.map_map_inv]
      change Res.mk B (π⁻¹ • π • x, π⁻¹ • π • h') = _
      rw [inv_smul_smul, inv_smul_smul]
    rw [hc' π⁻¹ (fun a ha => hπ' a (hsD (Finset.mem_coe.1 ha))),
      smul_eq_of_fixes_supp (fun a ha => hπ' a (hsD (hh ha))),
      hq π⁻¹ (fun a ha => hπ' a (Finset.mem_coe.1 ha)), FinPerm.map_map_inv, inv_smul_smul,
      e3] at ho''
    exact ho''.proof_anti (FinPerm.subset_map_of_fixes hπ' Finset.subset_union_left)
  · obtain ⟨B, N, c₁, h₁, r⟩ := aCovers_iff.1 hcv
    obtain ⟨π, hπ, r'⟩ := r.proof_rename hE kn subset_rfl (D ∪ s')
    exact (href.covers E (D ∪ s') q Finset.subset_union_right hN' hq' hf _ r'.covers).proof_back hE hN
      hπ Finset.subset_union_left kn'.tree kn'.part hq
  · obtain ⟨B, N, c₁, h₁, r, hd⟩ := aDivAt_iff.1 hdv
    obtain ⟨π, hπ, hd'⟩ := r.proof_divAt_change hE hI hW kn subset_rfl
      (Finset.subset_union_left (s₂ := s')) hd
    exact (href.divAt E (D ∪ s') q Finset.subset_union_right hN' hq' hf _ hd').proof_back hE hN
      hπ Finset.subset_union_left kn'.tree kn'.part hq
  · have h1 := AInfs.proof_change hE hI hW kn subset_rfl (Finset.subset_union_left (s₂ := s')) hi
    have h2 := href.infs E (D ∪ s') q Finset.subset_union_right hN' hq' hf h1
    exact AInfs.proof_change hE hI hW kn' Finset.subset_union_left subset_rfl h2

theorem RefNom.proof_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {s : Finset 𝔸} {c c' : Tree S.R X}
    {h : W} (href : M.RefNom s c c' h) :
    M.RefNom (s.map π.toEmbedding) (π • c) (π • c') (π • h) := by
  have down : ∀ (E : Env 𝔸 W) (q N acc q'), E.move q N acc q' →
      (E.twist π).move q (N.map π⁻¹.toEmbedding) acc q' := fun E q N acc q' hm => by
    change E.move q ((N.map π⁻¹.toEmbedding).map π.toEmbedding) acc q'
    rwa [FinPerm.map_inv_map]
  have up : ∀ (E : Env 𝔸 W) (q : E.Q), E.frame q = π • (E.twist π).frame q := fun E q =>
    (smul_inv_smul π (E.frame q)).symm
  refine ⟨fun E _ D q hsD hN hq hf N q'' o ho => ?_, fun E _ D q hsD hN hq hf q' hcv => ?_,
    fun E _ D q hsD hN hq hf q' hdv => ?_, fun E _ D q hsD hN hq hf hi => ?_⟩
  all_goals
    have hs' : s ⊆ D.map π⁻¹.toEmbedding := fun a ha => by
      rw [FinPerm.mem_map, inv_inv]
      exact hsD (by rw [FinPerm.mem_map, FinPerm.inv_apply_self]; exact ha)
    have hq' : @Supports 𝔸 (E.twist π).Q _ (↑(D.map π⁻¹.toEmbedding) : Set 𝔸) q :=
      (Env.proof_supports_twist (E := E) (π := π)).2 (by rwa [FinPerm.map_inv_map])
    have hf' : (E.twist π).Fits h q := by
      have := hf.proof_transport (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl)
      rwa [inv_smul_smul] at this
  · have h1 := ho.proof_transport hE (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl) (down E)
    rw [inv_smul_smul, inv_smul_smul] at h1
    have h2 := href.exits (E.twist π) _ q hs' (hN.proof_twist π) hq' hf' _ _ _ h1
    have h3 := h2.proof_transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π (up E)
      (fun _ _ _ _ hm => hm)
    rwa [FinPerm.map_inv_map, FinPerm.map_inv_map, smul_inv_smul] at h3
  · have h1 := hcv.proof_transport hE (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl)
      (down E)
    rw [inv_smul_smul, inv_smul_smul] at h1
    have h2 := href.covers (E.twist π) _ q hs' (hN.proof_twist π) hq' hf' _ h1
    have h3 := h2.proof_transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π (up E)
      (fun _ _ _ _ hm => hm)
    rwa [FinPerm.map_inv_map] at h3
  · have h1 := hdv.proof_transport hE (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl)
      (down E)
    rw [inv_smul_smul, inv_smul_smul] at h1
    have h2 := href.divAt (E.twist π) _ q hs' (hN.proof_twist π) hq' hf' _ h1
    have h3 := h2.proof_transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π (up E)
      (fun _ _ _ _ hm => hm)
    rwa [FinPerm.map_inv_map] at h3
  · have h1 := hi.proof_transport hE (E₁ := E) (E₂ := E.twist π) (fun q => q) π⁻¹ (fun _ => rfl)
      (down E)
    rw [inv_smul_smul, inv_smul_smul] at h1
    have h2 := href.infs (E.twist π) _ q hs' (hN.proof_twist π) hq' hf' h1
    have h3 := h2.proof_transport hE (E₁ := E.twist π) (E₂ := E) (fun q => q) π (up E)
      (fun _ _ _ _ hm => hm)
    rwa [FinPerm.map_inv_map] at h3

theorem AgreeNom.proof_supp_ret (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {s G : Finset 𝔸}
    {c : Tree S.R X} {x : X} {h : W} (hc : Supports (↑G : Set 𝔸) c) (hh : supp h ⊆ G)
    (hag : M.AgreeNom s c (Tree.ret x) h) : supp x ⊆ G := by
  obtain ⟨B, x', h', e, heq⟩ := (hag.exits (Env.triv 𝔸 W) s PUnit.unit subset_rfl
    (Env.proof_triv_named s) (Env.proof_triv_supports _ _) (Env.proof_triv_fits _ _) ∅ PUnit.unit _).2
    ⟨∅, x, h, AExits.ret _ _ _ _, rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.proof_mk_empty_eq heq)
  have hsub := (e.proof_known hI hW (G := G) ⟨Env.proof_triv_named G, hc, hh, Env.proof_triv_supports _ _⟩).proof_supp_ret
  have hB := congrArg (supp (𝔸 := 𝔸)) heq
  rw [Res.supp_mk, Res.supp_mk, Finset.sdiff_empty] at hB
  intro a ha
  have ha' : a ∈ supp (𝔸 := 𝔸) (x', h') := by
    rw [supp_prod]
    exact Finset.mem_union_left _ ha
  rw [hB] at ha'
  have h1 := hsub ha
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty] at h1 ha'
  tauto

theorem AgreeNom.proof_outcome_ret {s : Finset 𝔸} {c : Tree S.R X} {r : X} {h : W}
    (hag : M.AgreeNom s c (Tree.ret r) h) {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]
    {D : Finset 𝔸} {q q'' : E.Q} {B N : Finset 𝔸} {x : X} {h' : W} (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q)
    (e : M.AExits E D c h q B N x h' q'') : Res.mk B (x, h') = Res.mk ∅ (r, h) := by
  obtain ⟨B₀, x₀, h₀, e₀, heq⟩ := (hag.exits E D q hsD hN hq hf N q'' _).1 ⟨B, x, h', e, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := e₀.proof_of_ret
  exact heq

theorem AgreeNom.proof_not_exit {s : Finset 𝔸} {c : Tree S.R X} {h : W}
    (hag : M.AgreeNom s c ⊥ h) {x : X} {h' : W} : ¬ M.AExit s c h x h' := by
  rintro ⟨E, inst, D, q, B, N, q', hsD, hN, hq, hf, e⟩
  obtain ⟨B₀, x₀, h₀, e₀, -⟩ := (hag.exits E D q hsD hN hq hf N q' _).1 ⟨B, x, h', e, rfl⟩
  exact e₀.proof_not_bot

theorem AgreeNom.proof_exits_ret (hE : M.Equivariant) {s : Finset 𝔸} {c : Tree S.R X} {r : X}
    {w : W} (hag : M.AgreeNom s c (Tree.ret r) w) {B : Finset 𝔸} {x : X} {w' : W}
    (e : M.Exits c w B x w') : x = r ∧ w' = w := by
  obtain ⟨B₁, x₁, w₁, hav, heq⟩ := e.avoiding hE s
  exact Prod.mk.inj (Res.proof_mk_empty_eq (heq.trans
    (hag.proof_outcome_ret subset_rfl (Env.proof_triv_named s) (Env.proof_triv_supports _ _) (Env.proof_triv_fits _ _)
      hav.proof_along_triv)).symm)

theorem AgreeNom.proof_not_exits (hE : M.Equivariant) {s : Finset 𝔸} {c : Tree S.R X} {w : W}
    (hag : M.AgreeNom s c ⊥ w) {B : Finset 𝔸} {x : X} {w' : W} : ¬ M.Exits c w B x w' := by
  intro e
  obtain ⟨B₁, x₁, w₁, hav, -⟩ := e.avoiding hE s
  exact hag.proof_not_exit ⟨Env.triv 𝔸 W, inferInstance, s, PUnit.unit, _, _, PUnit.unit, subset_rfl,
    Env.proof_triv_named s, Env.proof_triv_supports _ _, Env.proof_triv_fits _ _, hav.proof_along_triv⟩

theorem AgreeNom.proof_exitsAv_ret (hE : M.Equivariant) {s : Finset 𝔸} {c : Tree S.R X} {r : X}
    {w : W} (hag : M.AgreeNom s c (Tree.ret r) w) (D : Finset 𝔸) :
    ∃ B, M.ExitsAv D c w B r w := by
  obtain ⟨B, x', w', e, heq⟩ := (hag.exits (Env.triv 𝔸 W) s PUnit.unit subset_rfl
    (Env.proof_triv_named s) (Env.proof_triv_supports _ _) (Env.proof_triv_fits _ _) ∅ PUnit.unit _).2
    ⟨∅, r, w, AExits.ret _ _ _ _, rfl⟩
  obtain ⟨B₁, x₁, w₁, hav, heq'⟩ := e.proof_exits_triv.1.avoiding hE D
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.proof_mk_empty_eq (heq.trans heq'))
  exact ⟨B₁, hav⟩

theorem proof_threadEnv_named (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {u : W}
    {G : Finset 𝔸} (hu : supp u ⊆ G) : (M.threadEnv u Y).Named G where
  frame := fun _ _ _ => rfl
  move := fun π hπ q N _ q' ⟨hs, hj, hd⟩ => by
    have hπu : π • u = u := smul_eq_of_fixes_supp fun a ha => hπ a (hu ha)
    refine ⟨hs.smul hE π, ?_, ?_⟩
    · have := NomSepAlg.join_smul π hj
      rwa [hπu] at this
    · have := (Finset.disjoint_map π.toEmbedding).2 hd
      rwa [map_supp, hπu] at this
  made := fun s q N _ q' hGs hq ⟨hs, hj, _⟩ => by
    have hq1 : Supports (↑s : Set 𝔸) q.1 := fun π hπ => congrArg Prod.fst (hq π hπ)
    have hq2 : supp q.2.1 ⊆ s := supp_subset fun π hπ => congrArg (fun p => p.2.1) (hq π hπ)
    obtain ⟨h1, h2⟩ := hs.supports hI hq1
    rw [Finset.union_eq_left.2 hq2] at h1 h2
    have h3 : supp q'.2.2 ⊆ s ∪ N := by
      rw [hW _ _ _ hj]
      exact Finset.union_subset h2 ((hu.trans hGs).trans Finset.subset_union_left)
    intro π hπ
    exact Prod.ext (h1 π hπ) (Prod.ext
      (smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (h2 ha)))
      (smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (h3 ha))))

theorem PExitsTo.proof_congr_nom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.PersInv L) {s : Finset 𝔸} {c₁ c₁' : Tree S.R X} {h₁ : W}
    (hag : M.AgreeNom s c₁ c₁' h₁) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W}
    {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s ∪ s₂ ∪ supp w ⊆ D)
    {o : Res 𝔸 ((X × Y) × W)} (h : M.PExitsTo D c₁ c₂ w o) : M.PExitsTo D c₁' c₂ w o := by
  have hw₀ := hW _ _ _ hw
  have hr₁ := hW _ _ _ hu
  have hsD : s ⊆ D := fun a ha => hD (by simp [ha])
  have hs₂D : s₂ ⊆ D := fun a ha => hD (by simp [ha])
  have hwD : supp w ⊆ D := fun a ha => hD (by simp [ha])
  have hN : (M.threadEnv u Y).Named D :=
    proof_threadEnv_named hE hI hW fun a ha => hwD (by simp [hw₀, hr₁, ha])
  have hq : Supports (↑D : Set 𝔸) ((c₂, h₂, r₁) : (M.threadEnv u Y).Q) := fun π hπ =>
    Prod.ext (hs₂ π fun a ha => hπ a (Finset.mem_coe.2 (hs₂D (Finset.mem_coe.1 ha))))
      (Prod.ext (smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hwD (by
          simp [hw₀, hr₁, ha]))))
        (smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hwD (by simp [hw₀, ha])))))
  obtain ⟨B, x, y, w', hp, rfl⟩ := h
  obtain ⟨B₁, N, h₁', k', g', ea, e₂, hk', hj', rfl⟩ := hp.along hW hJ hL hc₁ hc₂ hu hw
  obtain ⟨B₁', x', h'', ea', heq⟩ :=
    (hag.exits _ D _ hsD hN hq ⟨w, hw⟩ N _ _).1 ⟨B₁, x, h₁', ea, rfl⟩
  obtain ⟨w'', hj'', hp'⟩ := ea'.pool hW hL rfl rfl hc₂ hu hw
  refine ⟨B₁' ∪ N, x', y, w'', hp', ?_⟩
  have hsup := e₂.supp_subset_union hI hs₂
  rw [supp_prod] at hsup
  have hF : s₂ ∪ supp h₂ ∪ N ⊆ D ∪ N := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (hs₂D ha)
    · exact Or.inl (hwD (by simp [hw₀, hr₁, ha]))
    · exact Or.inr ha
  rw [Finset.union_comm B₁ N, Finset.union_comm B₁' N]
  refine Res.mk_join_congr hW (F := D ∪ N) heq ea.disjoint ea'.disjoint
    (fun a ha => hF (hsup (Finset.mem_union_left _ ha))) ?_ Finset.subset_union_right hj' hj''
  intro a ha
  rw [hW _ _ _ hk'] at ha
  rcases Finset.mem_union.1 ha with ha | ha
  · exact hF (hsup (Finset.mem_union_right _ ha))
  · exact Finset.mem_union_left _ (hwD (by simp [hw₀, hr₁, ha]))

theorem proof_par_congr_nom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hJ' : M.PersInv J') (hL : M.PersInv L) {s : Finset 𝔸} {c₁ c₁' : Tree S.R X} {h₁ : W}
    (hag : M.AgreeNom s c₁ c₁' h₁) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W}
    {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s ∪ s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o ↔ M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w ↔ M.PDiv D c₁' c₂ w) := by
  have hw₀ := hW _ _ _ hw
  have hr₁ := hW _ _ _ hu
  have hsD : s ⊆ D := fun a ha => hD (by simp [ha])
  have hs₂D : s₂ ⊆ D := fun a ha => hD (by simp [ha])
  have hwD : supp w ⊆ D := fun a ha => hD (by simp [ha])
  have hN : (M.threadEnv u Y).Named D :=
    proof_threadEnv_named hE hI hW fun a ha => hwD (by simp [hw₀, hr₁, ha])
  have hq : Supports (↑D : Set 𝔸) ((c₂, h₂, r₁) : (M.threadEnv u Y).Q) := fun π hπ =>
    Prod.ext (hs₂ π fun a ha => hπ a (Finset.mem_coe.2 (hs₂D (Finset.mem_coe.1 ha))))
      (Prod.ext (smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hwD (by
          simp [hw₀, hr₁, ha]))))
        (smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hwD (by simp [hw₀, ha])))))
  have hf : (M.threadEnv u Y).Fits h₁ (c₂, h₂, r₁) := ⟨w, hw⟩
  refine ⟨fun o => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact PExitsTo.proof_congr_nom hE hI hW hJ hL hag hc₁ hc₂ hu hw hs₂ hD
  · exact PExitsTo.proof_congr_nom hE hI hW hJ' hL hag.proof_symm hc₁' hc₂ hu hw hs₂ hD
  · exact PDiv.congr_along hW hJ hL (fun q' => (hag.covers _ D _ hsD hN hq hf q').1)
      (fun q' => (hag.divAt _ D _ hsD hN hq hf q').1) (hag.infs _ D _ hsD hN hq hf).1 hc₁ hc₂ hu hw
  · exact PDiv.congr_along hW hJ' hL (fun q' => (hag.covers _ D _ hsD hN hq hf q').2)
      (fun q' => (hag.divAt _ D _ hsD hN hq hf q').2) (hag.infs _ D _ hsD hN hq hf).2 hc₁' hc₂ hu
      hw

end Machine

end SSA
