module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolShows.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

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

variable [MulAction (FinPerm 𝔸) E.Q]

omit [Infinite 𝔸] in
theorem UpTo.proof_comp {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {G G₁ G₂ : Finset 𝔸} (h1 : G ⊆ G₁)
    (h2 : G ⊆ G₂) {x : Cfg 𝔸 S W Fml X × E.Q} (h : UpTo G₁ (UpTo G₂ Φ) x) : UpTo G Φ x := by
  obtain ⟨ρ, hρ, π, hπ, hΦ⟩ := h
  refine ⟨π * ρ, fun a ha => ?_, ?_⟩
  · rw [FinPerm.mul_apply, hρ a (h1 ha), hπ a (h2 ha)]
  · rw [mul_smul]
    exact hΦ

namespace ShLeB387

variable {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {G G' D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem proof_mono (hG : G' ⊆ G) (h : ShLeB387 M sem E G u v) : ShLeB387 M sem E G' u v where
  fin Φ d hΦ hf := (h.fin Φ d hΦ hf).mono fun _ hx => hx.mono hG
  inf := h.inf

theorem proof_of_poolLe (h : PoolLe M sem E D σ σ' q) : ShLeB387 M sem E G (D, σ, q) (D, σ', q) where
  fin Φ d hΦ hf := by
    obtain ⟨⟨Dw, σw, qw⟩, hr, hw, hd⟩ := hf
    have h1 : ∀ x : Cfg 𝔸 S W Fml X × E.Q, Φ x → UpTo G Φ x := fun x hx =>
      ⟨1, fun _ _ => rfl, by rw [one_smul]; exact hx⟩
    cases d with
    | false =>
      rcases hΦ.1 σw qw hw with he | hall
      · obtain ⟨-, D₂, hr₂⟩ := h.ends σw qw ⟨he, Dw, hr⟩
        exact ⟨(D₂, σw, qw), hr₂, h1 _ hw, fun e => nomatch e⟩
      · obtain ⟨D₂, σ₂, hr₂⟩ := h.covers qw ⟨Dw, σw, hr⟩
        exact ⟨(D₂, σ₂, qw), hr₂, h1 _ (hall σ₂), fun e => nomatch e⟩
    | true =>
      obtain ⟨D₂, σ₂, hr₂, hd₂⟩ := h.divAt qw ⟨Dw, σw, hr, hd rfl⟩
      exact ⟨(D₂, σ₂, qw), hr₂, h1 _ (hΦ.2 rfl σw σ₂ qw hw), fun _ => hd₂⟩
  inf := h.infs

theorem proof_poolLe (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShLeB387 M sem E D (D, σ, q) (D, σ', q)) (hK : Known E D σ' q) :
    PoolLe M sem E D σ σ' q := by
  have inv : ∀ {π : FinPerm 𝔸}, (∀ a ∈ D, π a = a) → ∀ a ∈ D, π⁻¹ a = a := fun hπ a ha =>
    FinPerm.inv_apply_of_fixes (hπ a ha)
  refine ⟨?_, ?_, ?_, h.inf⟩
  · rintro σf q' ⟨he, Df, hr⟩
    obtain ⟨⟨Dw, σw, qw⟩, hr', ⟨π, hπ, e⟩, -⟩ := h.fin (fun x => x = (σf, q')) false
      ⟨fun σ₁ q₁ e => Or.inl (by rw [(Prod.mk.inj e).1]; exact he), fun e => nomatch e⟩
      ⟨(Df, σf, q'), hr, rfl, fun e => nomatch e⟩
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have e₁' : σw = π⁻¹ • σf := by rw [← e₁, inv_smul_smul]
    have e₂' : qw = π⁻¹ • q' := by rw [← e₂, inv_smul_smul]
    rw [e₁', e₂'] at hr'
    exact Ends.rename hE hsem hK (inv hπ)
      ⟨by rw [Cfg.smul_pool, FMap.smul_dom, he, Finset.map_empty], Dw, hr'⟩
  · rintro q' ⟨Df, σf, hr⟩
    obtain ⟨⟨Dw, σw, qw⟩, hr', ⟨π, hπ, e⟩, -⟩ := h.fin (fun x => x.2 = q') false
      ⟨fun σ₁ q₁ e => Or.inr fun _ => e, fun e => nomatch e⟩
      ⟨(Df, σf, q'), hr, rfl, fun e => nomatch e⟩
    have e₂ : π • qw = q' := e
    have e₂' : qw = π⁻¹ • q' := by rw [← e₂, inv_smul_smul]
    rw [e₂'] at hr'
    exact Covers.rename hE hsem hK (inv hπ) ⟨Dw, σw, hr'⟩
  · rintro q' ⟨Df, σf, hr, hd⟩
    obtain ⟨⟨Dw, σw, qw⟩, hr', ⟨π, hπ, e⟩, hd'⟩ := h.fin (fun x => x.2 = q') true
      ⟨fun σ₁ q₁ e => Or.inr fun _ => e, fun _ _ _ _ e => e⟩
      ⟨(Df, σf, q'), hr, rfl, fun _ => hd⟩
    have e₂ : π • qw = q' := e
    have e₂' : qw = π⁻¹ • q' := by rw [← e₂, inv_smul_smul]
    rw [e₂'] at hr' hd'
    exact DivAt.rename hE hsem hK (inv hπ) ⟨Dw, σw, hr', hd' rfl⟩

theorem proof_trans (h₁ : ShLeB387 M sem E G u v) (h₂ : ShLeB387 M sem E G v w) : ShLeB387 M sem E G u w where
  fin Φ d hΦ hf :=
    (h₂.fin (UpTo G Φ) d (hΦ.upTo G) (h₁.fin Φ d hΦ hf)).mono fun _ hx =>
      UpTo.proof_comp (Finset.Subset.refl G) (Finset.Subset.refl G) hx
  inf hi := h₂.inf (h₁.inf hi)

theorem proof_fewer (h : ShLeB387 M sem E G u (D, σ, q)) (hD : D' ⊆ D) : ShLeB387 M sem E G u (D', σ, q) where
  fin Φ d hΦ hf :=
    (fewer_sim (M := M) (sem := sem) (E := E)).fin (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2)
      (fun _ _ hR hx => by rw [hR.2]; exact hx) (v := (D', σ, q)) ⟨hD, rfl⟩ (h.fin Φ d hΦ hf)
  inf hi := (fewer_sim (M := M) (sem := sem) (E := E)).inf
    (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) (v := (D', σ, q)) ⟨hD, rfl⟩ (h.inf hi)

theorem proof_rename (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) (hK : Known E D σ q) (hG : G ⊆ D) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) (s : Finset 𝔸) :
    ShLeB387 M sem E G (D, σ, q) (D.map π.toEmbedding ∪ s, π • σ, π • q) := by
  have hR₀ : MoreRel E G s (D, σ, q) (D.map π.toEmbedding ∪ s, π • σ, π • q) :=
    ⟨hG, hK, π, hπ, rfl⟩
  have hS := more_sim (M := M) hW hE hsem hN s
  refine ⟨fun Φ d hΦ hf => hS.fin (fun x y hR hx => ?_) hR₀ hf, fun hi => hS.inf hR₀ hi⟩
  obtain ⟨-, -, π, hπ, rfl⟩ := hR
  refine ⟨π⁻¹, fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha), ?_⟩
  show Φ (π⁻¹ • (π • x.2.1, π • x.2.2))
  rw [Prod.smul_mk, inv_smul_smul, inv_smul_smul]
  exact hx

theorem proof_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hG : G ⊆ D) (hD : D ⊆ D') : ShLeB387 M sem E G (D, σ, q) (D', σ, q) := by
  have h := (proof_rename (M := M) hW hE hsem hK.env hK (Finset.Subset.refl D) (π := 1)
    (fun _ _ => rfl) D').proof_mono hG
  rwa [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul,
    Finset.union_eq_right.2 hD] at h

theorem proof_of_runsFirst {Y : Type u} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (h : RunsFirst M sem E s D σ q c k) (hG : G ⊆ D)
    (hle : ∀ D₁ y p', TRun M sem E s k c (D, σ, q) y (D₁, σ.setThr s (k y) p', q) →
      ShLeB387 M sem E G (D₁, σ.setThr s (k y) p', q) v) : ShLeB387 M sem E G (D, σ, q) v where
  fin Φ d hΦ hf := by
    obtain ⟨D₁, y, p', hrun, hf'⟩ := h.1 Φ d hΦ.1 hΦ.2 hf
    exact ((hle D₁ y p' hrun).fin (UpTo D Φ) d (hΦ.upTo D) hf').mono fun _ hx =>
      UpTo.proof_comp (Finset.Subset.refl G) hG hx
  inf hi := by
    obtain ⟨D₁, y, p', hrun, hi'⟩ := h.2 hi
    exact (hle D₁ y p' hrun).inf hi'

theorem proof_of_lead
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).Lead (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (hSw : ∀ u v, Sw u v → ShLeB387 M sem E G u v) (hR : R u v) : ShLeB387 M sem E G u v where
  fin Φ d hΦ hf := by
    obtain ⟨x, hr, hx, hd⟩ := hf
    rcases h.reach hR hr with ⟨v', hv', hR'⟩ | ⟨u₁, v₁, hu₁, hv₁, hsw, hr₁⟩
    · obtain ⟨e₁, e₂⟩ := hq _ _ hR'
      cases d with
      | false =>
        refine ⟨v', hv', ⟨1, fun _ _ => rfl, ?_⟩, fun e => nomatch e⟩
        rw [one_smul]
        rcases hΦ.1 x.2.1 x.2.2 hx with he | hall
        · rw [show v'.2 = x.2 from Prod.ext (e₂ he) e₁]
          exact hx
        · have h1 := hall v'.2.1
          rw [← e₁] at h1
          exact h1
      | true =>
        rcases (hd rfl).unfold with hb | ⟨x₁, hs, hd₁⟩
        · exact (h.bot _ _ hR' hb).elim
        · have e₃ : x₁.2.2 = x.2.2 := sreach_env (Relation.ReflTransGen.single hs)
          have hx₁ : Φ x₁.2 := by
            have h1 := hΦ.2 rfl x.2.1 x₁.2.1 x.2.2 hx
            rw [← e₃] at h1
            exact h1
          exact Sys.Fin.of_reach hv' ((hSw _ _ (h.step _ _ _ hR' hs)).fin Φ true hΦ
            ⟨x₁, Sys.Reach.refl _, hx₁, fun _ => hd₁⟩)
    · exact Sys.Fin.of_reach hv₁ ((hSw _ _ hsw).fin Φ d hΦ ⟨x, hr₁, hx, hd⟩)
  inf hi := by
    rcases h.inf hR hi with hi' | ⟨u₁, v₁, -, hv₁, hsw, hi₁⟩
    · exact hi'
    · exact Sys.Inf.of_reach hv₁ ((hSw _ _ hsw).inf hi₁)

end ShLeB387

end Pool

end SSA
