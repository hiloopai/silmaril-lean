module

public import Silmaril.SSA.Krishnaswami9BA.RA.SchedNom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SchedNom.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace RAV

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X]

theorem RPoolExitsV.proof_exitsN {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (h : RPoolExitsV MR c m B x V m') : ∃ n, RPoolExitsN9BA MR n c m B x V m' := by
  induction h with
  | done hx => exact ⟨0, .done hx⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hs hn⟩

theorem RPoolExitsN9BA.proof_smul (hE : MR.Equivariant) {n : ℕ} {c : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    {B : Finset 𝔸} {x : X} {V : RA.View 𝔸} (h : RPoolExitsN9BA MR n c m B x V m')
    (π : FinPerm 𝔸) :
    RPoolExitsN9BA MR n (π • c) (π • m) (B.map π.toEmbedding) (π • x) (π • V) (π • m') := by
  induction h with
  | @done c m x hx =>
    rw [Finset.map_empty, Views.smul_view]
    exact .done (St.done_smul.2 hx)
  | step hs _ ih =>
    rw [Finset.map_union]
    exact .step (hs.smul hE π) ih

open Machine in
theorem RPoolExitsV.proof_chain (hE : MR.Equivariant) {α : Type*}
    (Rl : St 𝔸 S X × Views 𝔸 → Mem → α → Prop) (F : α → Finset 𝔸)
    (T : α → Finset 𝔸 → α → Prop)
    (hstep : ∀ (c : St 𝔸 S X × Views 𝔸) (m : Mem) (a : α) (B : Finset 𝔸)
      (c' : St 𝔸 S X × Views 𝔸) (m' : Mem),
      Rl c m a → RPoolStep MR c m B c' m' → Disjoint B (F a) → ∃ a', T a B a' ∧ Rl c' m' a')
    {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X} {V : RA.View 𝔸} {a : α}
    (h : RPoolExitsV MR c m B x V m') (hR : Rl c m a) :
    ∃ (B₁ : Finset 𝔸) (x₁ : X) (m₁ : Mem) (c₁ : St 𝔸 S X × Views 𝔸) (a₁ : α),
      Chain T a B₁ a₁ ∧ Rl c₁ m₁ a₁ ∧ c₁.1.Done x₁ ∧
        Res.mk B (x, V, m') = Res.mk B₁ (x₁, c₁.2.view Thr.main, m₁) := by
  obtain ⟨n, hn⟩ := h.proof_exitsN
  clear h
  induction n generalizing c m B x V m' a with
  | zero =>
    cases hn with
    | done hx => exact ⟨∅, x, m, c, a, Chain.refl a, hR, hx, rfl⟩
  | succ n ih =>
    cases hn with
    | @step _ _ c' _ m₀ _ B B' _ _ hs htl =>
      -- move the names of the first step to names that `T` does not know and that are new for
      -- all of the run
      obtain ⟨ρ, hρfix, hρD⟩ :=
        exists_fresh_swap B (F a ∪ supp c.1 ∪ supp c.2 ∪ supp m ∪ supp (x, V, m'))
      have hfix' : ∀ b, b ∉ B → b ∈ F a ∪ supp c.1 ∪ supp c.2 ∪ supp m ∪ supp (x, V, m') →
          ρ b = b :=
        fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
      have hρσ : ρ • c.1 = c.1 := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_st hB hb) (by simp [hb])
      have hρ𝒱 : ρ • c.2 = c.2 := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_views hB hb) (by simp [hb])
      have hρc : ρ • c = c := Prod.ext hρσ hρ𝒱
      have hρm : ρ • m = m := smul_eq_of_fixes_supp fun b hb =>
        hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_mem hB hb) (by simp [hb])
      have hs' := hs.smul hE ρ
      rw [hρc, hρm] at hs'
      obtain ⟨a', hT, hR'⟩ := hstep c m a _ _ _ hR hs' (hρD.mono_right fun b hb => by
        simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl hb))))
      -- the rest of the run, carried along `ρ`
      obtain ⟨B₂, x₂, m₂, c₂, a₂, hch, hR₂, hdone, heq⟩ := ih hR' (htl.proof_smul hE ρ)
      refine ⟨_, x₂, m₂, c₂, a₂, Chain.step hT hch, hR₂, hdone, ?_⟩
      -- the outcome is fixed by `ρ`
      have hfix : ρ • Res.mk (B ∪ B') (x, V, m') = Res.mk (B ∪ B') (x, V, m') :=
        smul_eq_of_fixes_supp fun b hb => by
          rw [Res.supp_mk, Finset.mem_sdiff, Finset.mem_union, not_or] at hb
          exact hfix' b hb.2.1 (Finset.mem_union_right _ hb.1)
      rw [← hfix, Res.smul_mk, Finset.map_union, ← Res.nu_mk, ← Res.nu_mk]
      exact congrArg (Res.nu (B.map ρ.toEmbedding)) heq

theorem RPoolDiverges.proof_smul (hE : MR.Equivariant) {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolDiverges MR c m) (π : FinPerm 𝔸) : RPoolDiverges MR (π • c) (π • m) := by
  obtain ⟨𝓓, h0, hstep⟩ := h
  refine ⟨fun c m => 𝓓 (π⁻¹ • c) (π⁻¹ • m), ?_, ?_⟩
  · show 𝓓 (π⁻¹ • π • c) (π⁻¹ • π • m)
    rw [inv_smul_smul, inv_smul_smul]
    exact h0
  intro c m hc
  rcases hstep _ _ hc with ⟨i, hi⟩ | ⟨B, c', m', hs, hd⟩
  · refine Or.inl ⟨π • i, ?_⟩
    have h1 := St.smul_tree π (π⁻¹ • c).1 i
    rw [hi] at h1
    have e : π • (π⁻¹ • c).1 = c.1 := congrArg Prod.fst (smul_inv_smul π c)
    rw [e] at h1
    exact h1.trans (congrArg some (Tree.smul_bot π))
  · have hs' := hs.smul hE π
    rw [smul_inv_smul, smul_inv_smul] at hs'
    refine Or.inr ⟨_, _, _, hs', ?_⟩
    show 𝓓 (π⁻¹ • π • c') (π⁻¹ • π • m')
    rw [inv_smul_smul, inv_smul_smul]
    exact hd

theorem RPoolDiverges.proof_step_avoid (hE : MR.Equivariant) {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolDiverges MR c m) (F : Finset 𝔸) :
    (∃ i, c.1.tree i = some ⊥) ∨
      ∃ B c' m', RPoolStep MR c m B c' m' ∧ Disjoint B F ∧ RPoolDiverges MR c' m' := by
  obtain ⟨𝓓, h0, hstep⟩ := h
  rcases hstep _ _ h0 with hb | ⟨B, c', m', hs, hd⟩
  · exact Or.inl hb
  · have hdiv : RPoolDiverges MR c' m' := ⟨𝓓, hd, hstep⟩
    obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_swap B (F ∪ supp c.1 ∪ supp c.2 ∪ supp m)
    have hfix' : ∀ b, b ∉ B → b ∈ F ∪ supp c.1 ∪ supp c.2 ∪ supp m → ρ b = b :=
      fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
    have hρσ : ρ • c.1 = c.1 := smul_eq_of_fixes_supp fun b hb =>
      hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_st hB hb) (by simp [hb])
    have hρ𝒱 : ρ • c.2 = c.2 := smul_eq_of_fixes_supp fun b hb =>
      hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_views hB hb) (by simp [hb])
    have hρc : ρ • c = c := Prod.ext hρσ hρ𝒱
    have hρm : ρ • m = m := smul_eq_of_fixes_supp fun b hb =>
      hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_mem hB hb) (by simp [hb])
    have hs' := hs.smul hE ρ
    rw [hρc, hρm] at hs'
    exact Or.inr ⟨_, _, _, hs', hρD.mono_right fun b hb => by
      simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hb)), hdiv.proof_smul hE ρ⟩

theorem RPoolStuck9BA.proof_smul (hE : MR.Equivariant) {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolStuck9BA MR c m) (π : FinPerm 𝔸) : RPoolStuck9BA MR (π • c) (π • m) := by
  obtain ⟨σ, 𝒱⟩ := c
  rcases h with ⟨hnd, hne⟩ | ⟨i, k, v, κ, htr, hs⟩
  · refine Or.inl ⟨fun ⟨x, hx⟩ => hnd ⟨π⁻¹ • x, ?_⟩, fun i hi => hne (π⁻¹ • i) ?_⟩
    · have hx' : (π • σ).Done (π • π⁻¹ • x) := by rw [smul_inv_smul]; exact hx
      exact St.done_smul.1 hx'
    · have hi' : (π • σ).Enabled (π • π⁻¹ • i) := by rw [smul_inv_smul]; exact hi
      exact St.enabled_smul.1 hi'
  · refine Or.inr ⟨π • i, k, π • v, _, St.tree_smul_node htr π, ?_⟩
    have h1 := hE π (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m
    rw [hs] at h1
    show MR.step (⟨k, ((π • v : S.Arg k), (π • 𝒱).view (π • i))⟩ : (S.withView 𝔸).Act) (π • m) =
      some ∅
    rw [← Views.smul_view]
    exact h1.trans (congrArg some (Set.image_empty _))

theorem RPoolDeadlocks9BA.proof_deadlocksIn {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolDeadlocks9BA MR c m) : ∃ n, RPoolDeadlocksIn MR n c m := by
  obtain ⟨c', m', hr, hf⟩ := h
  induction hr with
  | refl => exact ⟨0, hf⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih hf
    exact ⟨n + 1, _, _, _, hs, hn⟩

theorem RPoolDeadlocksIn.proof_smul (hE : MR.Equivariant) (π : FinPerm 𝔸) :
    ∀ (n : ℕ) {c : St 𝔸 S X × Views 𝔸} {m : Mem}, RPoolDeadlocksIn MR n c m →
      RPoolDeadlocksIn MR n (π • c) (π • m)
  | 0, _, _, h => RPoolStuck9BA.proof_smul hE h π
  | n + 1, _, _, ⟨_, _, _, hs, hn⟩ => ⟨_, _, _, hs.smul hE π, RPoolDeadlocksIn.proof_smul hE π n hn⟩

theorem RPoolDeadlocksIn.proof_avoid (hE : MR.Equivariant) {n : ℕ} {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolDeadlocksIn MR (n + 1) c m) (F : Finset 𝔸) :
    ∃ B c' m', RPoolStep MR c m B c' m' ∧ Disjoint B F ∧ RPoolDeadlocksIn MR n c' m' := by
  obtain ⟨B, c', m', hs, hn⟩ := h
  obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_swap B (F ∪ supp c.1 ∪ supp c.2 ∪ supp m)
  have hfix' : ∀ b, b ∉ B → b ∈ F ∪ supp c.1 ∪ supp c.2 ∪ supp m → ρ b = b :=
    fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
  have hρσ : ρ • c.1 = c.1 := smul_eq_of_fixes_supp fun b hb =>
    hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_st hB hb) (by simp [hb])
  have hρ𝒱 : ρ • c.2 = c.2 := smul_eq_of_fixes_supp fun b hb =>
    hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_views hB hb) (by simp [hb])
  have hρc : ρ • c = c := Prod.ext hρσ hρ𝒱
  have hρm : ρ • m = m := smul_eq_of_fixes_supp fun b hb =>
    hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_mem hB hb) (by simp [hb])
  have hs' := hs.smul hE ρ
  rw [hρc, hρm] at hs'
  exact ⟨_, _, _, hs', hρD.mono_right fun b hb => by
    simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hb)), hn.proof_smul hE ρ n⟩

end RAV

end SSA
