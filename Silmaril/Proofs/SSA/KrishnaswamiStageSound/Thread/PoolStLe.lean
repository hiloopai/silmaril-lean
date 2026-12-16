module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolStLe.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStLe.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

theorem proof_noAct_of_dead (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hG : Sound M sem E u)
    (hd : (sys M sem E).Dead u) : u.2.1.NoAct := by
  intro t a κ p ht k hk
  obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd ht
  cases hw with
  | act hc hne hno =>
    obtain ⟨B, b, w', hact, hdB⟩ := not_waits_act hnb hne u.1
    exact hno B b w' hact hdB
  | join hc _ =>
    cases Tree.node_act_inj hc
    cases hk
  | acquire hc _ =>
    cases Tree.node_act_inj hc
    cases hk

variable [MulAction (FinPerm 𝔸) E.Q]

namespace StLe

variable {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {G G' D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q q₂ : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_mono (hG : G' ⊆ G) (h : StLe M sem E G u v) : StLe M sem E G' u v := fun q' hs => by
  obtain ⟨π, hπ, h1⟩ := h q' hs
  exact ⟨π, fun a ha => hπ a (hG ha), h1⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_trans (h₁ : StLe M sem E G u v) (h₂ : StLe M sem E G v w) : StLe M sem E G u w :=
  fun q' hs => by
    obtain ⟨π₁, hπ₁, h1⟩ := h₁ q' hs
    obtain ⟨π₂, hπ₂, h2⟩ := h₂ _ h1
    refine ⟨π₂ * π₁, fun a ha => ?_, ?_⟩
    · rw [FinPerm.mul_apply, hπ₁ a ha, hπ₂ a ha]
    · rw [mul_smul]
      exact h2

theorem proof_fewer (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : StLe M sem E G u (D, σ, q)) (hD : D' ⊆ D) (hK : Known E D' σ q) :
    StLe M sem E G u (D', σ, q) := fun q' hs => by
  obtain ⟨π, hπ, D₁, σ₁, hr₁, hne, hd⟩ := h q' hs
  obtain ⟨v', hr', -, he⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).reach
    (u := (D, σ, q)) (v := (D', σ, q)) ⟨hD, rfl⟩ hr₁
  obtain ⟨D₂, τ⟩ := v'
  obtain rfl : τ = (σ₁, π • q') := he
  exact ⟨π, hπ, D₂, σ₁, hr', hne, dead_names hW hE hsem (Known.reach hW hr' hK) hd⟩

theorem proof_rename (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hK : Known E D σ q) (hG : G ⊆ D) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) (s : Finset 𝔸) (hD' : D' ⊆ D.map π.toEmbedding ∪ s)
    (hK' : Known E D' (π • σ) (π • q)) :
    StLe M sem E G (D, σ, q) (D', π • σ, π • q) := by
  rintro q' ⟨D₁, σ₁, hr₁, hne, hd⟩
  have hR₀ : MoreRel E G s (D, σ, q) (D.map π.toEmbedding ∪ s, π • σ, π • q) :=
    ⟨hG, hK, π, hπ, rfl⟩
  obtain ⟨v', hr', -, -, ρ, hρ, rfl⟩ := (more_sim (M := M) hW hE hsem hN s).reach hR₀ hr₁
  obtain ⟨v'', hr'', -, he⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).reach
    (u := (D.map π.toEmbedding ∪ s, π • σ, π • q)) (v := (D', π • σ, π • q)) ⟨hD', rfl⟩ hr'
  obtain ⟨D₂, τ⟩ := v''
  obtain rfl : τ = (ρ • σ₁, ρ • q') := he
  have hne' : (ρ • σ₁).pool.dom ≠ ∅ := by
    rw [Cfg.smul_pool, FMap.smul_dom]
    exact fun e => hne (Finset.map_eq_empty.1 e)
  exact ⟨ρ, hρ, D₂, ρ • σ₁, hr'', hne',
    dead_names hW hE hsem (Known.reach hW hr'' hK') (dead_smul hE hsem hN hρ hd)⟩

theorem proof_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hG : G ⊆ D) (hD : D ⊆ D') : StLe M sem E G (D, σ, q) (D', σ, q) := by
  have h := (proof_rename (M := M) (D' := D') hW hE hsem hK.env hK (Finset.Subset.refl D) (π := 1)
    (fun _ _ => rfl) D' Finset.subset_union_right
    (by rw [one_smul, one_smul]; exact hK.mono hD)).proof_mono hG
  rwa [one_smul, one_smul] at h

theorem proof_of_runsFirst_noAct (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    {Y : Type u} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (h : RunsFirstNoAct M sem E s D σ q c k)
    (hK : Known E D σ q) (hS : Sound M sem E (D, σ, q)) (hG : G ⊆ D)
    (hle : ∀ D₁ y p', TRun M sem E s k c (D, σ, q) y (D₁, σ.setThr s (k y) p', q) →
      StLe M sem E G (D₁, σ.setThr s (k y) p', q) v) : StLe M sem E G (D, σ, q) v := by
  rintro q' ⟨Dx, σx, hr, hne, hd⟩
  obtain ⟨D₁, y, p', hrun, ⟨Dw, σw, qw⟩, hrw, ⟨π, hπ, -, hne', eq, Dd, hdd⟩, -⟩ := h.1
    (fun x => x.1.NoAct ∧ x.1.pool.dom ≠ ∅ ∧ x.2 = q' ∧ ∃ D', (sys M sem E).Dead (D', x.1, x.2))
    false (fun σ' q'' hx => Or.inl hx.1) (fun e => nomatch e)
    ⟨(Dx, σx, q'), hr, ⟨proof_noAct_of_dead hnb (hS.reach hr) hd, hne, rfl, Dx, hd⟩,
      fun e => nomatch e⟩
  have hπ' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  have eq₁ : π • qw = q' := eq
  have eq' : qw = π⁻¹ • q' := by rw [← eq₁, inv_smul_smul]
  have hKw : Known E Dw σw qw := Known.reach hW (hrun.srun.reach.trans hrw) hK
  have hdw : (sys M sem E).Dead (Dw, σw, qw) := by
    have h1 := dead_smul hE hsem hK.env hπ'
      (show (sys M sem E).Dead (Dd, π • σw, π • qw) from hdd)
    rw [inv_smul_smul, inv_smul_smul] at h1
    exact dead_names hW hE hsem hKw h1
  have hnew : σw.pool.dom ≠ ∅ := fun e => hne' (by
    show (π • σw).pool.dom = ∅
    rw [Cfg.smul_pool, FMap.smul_dom, e, Finset.map_empty])
  obtain ⟨π₂, hπ₂, hst⟩ := hle D₁ y p' hrun qw ⟨Dw, σw, hrw, hnew, hdw⟩
  refine ⟨π₂ * π⁻¹, fun a ha => ?_, ?_⟩
  · rw [FinPerm.mul_apply, hπ' a (hG ha), hπ₂ a ha]
  · rw [mul_smul, ← eq']
    exact hst

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_of_lead
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).Lead (sys M sem E) R Sw)
    (hnd : ∀ x v', R x v' → (sys M sem E).Reach u x → x.2.1.pool.dom ≠ ∅ →
      ¬ (sys M sem E).Dead x)
    (hSw : ∀ u₁ v₁, Sw u₁ v₁ → (sys M sem E).Reach u u₁ → (sys M sem E).Reach v v₁ →
      StLe M sem E G u₁ v₁) (hR : R u v) : StLe M sem E G u v := by
  rintro q' ⟨Dx, σx, hr, hne, hd⟩
  rcases h.reach hR hr with ⟨v', -, hR'⟩ | ⟨u₁, v₁, hu₁, hv₁, hsw, hr₁⟩
  · exact (hnd _ _ hR' hr hne hd).elim
  · obtain ⟨π, hπ, D₂, σ₂, hr₂, hne₂, hd₂⟩ := hSw u₁ v₁ hsw hu₁ hv₁ q' ⟨Dx, σx, hr₁, hne, hd⟩
    exact ⟨π, hπ, D₂, σ₂, Sys.Reach.trans hv₁ hr₂, hne₂, hd₂⟩

end StLe

end Pool

end SSA
