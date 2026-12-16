module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolShows.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolShows.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St St' : Type*}

namespace Lead

variable {U : Sys St} {V : Sys St'} {R Sw : St → St' → Prop}

theorem proof_reach (h : Lead U V R Sw) {u u' : St} {v : St'} (hR : R u v) (hr : U.Reach u u') :
    (∃ v', V.Reach v v' ∧ R u' v') ∨
      ∃ u₁ v₁, U.Reach u u₁ ∧ V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Reach u₁ u' := by
  induction hr with
  | refl => exact Or.inl ⟨v, Reach.refl v, hR⟩
  | @tail u₁ u₂ hr₁ ht ih =>
    rcases ih with ⟨v₁, hv₁, hR₁⟩ | ⟨us, vs, hus, hvs, hsw, hrs⟩
    · rcases ht with hs | ⟨b, hm⟩
      · exact Or.inr ⟨u₂, v₁, hr₁.tail (Or.inl hs), hv₁, h.step u₁ v₁ u₂ hR₁ hs, Reach.refl u₂⟩
      · obtain ⟨b', v₂, hv₂, -, hR₂⟩ := h.move u₁ v₁ b u₂ hR₁ hm
        exact Or.inl ⟨v₂, hv₁.trans (Reach.move hv₂), hR₂⟩
    · exact Or.inr ⟨us, vs, hus, hvs, hsw, hrs.tail ht⟩

theorem proof_inf (h : Lead U V R Sw) {u : St} {v : St'} (hR : R u v) (hi : U.Inf u) :
    V.Inf v ∨ ∃ u₁ v₁, U.Reach u u₁ ∧ V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Inf u₁ := by
  by_cases hex : ∃ u₁ v₁, U.Reach u u₁ ∧ V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Inf u₁
  · exact Or.inr hex
  · refine Or.inl ⟨fun v₀ => ∃ u₀, R u₀ v₀ ∧ U.Inf u₀ ∧ U.Reach u u₀ ∧ V.Reach v v₀,
      ⟨u, hR, hi, Reach.refl u, Reach.refl v⟩, ?_⟩
    rintro v₀ ⟨u₀, hR₀, hi₀, hu₀, hr₀⟩
    obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi₀.unfold
    rcases h.proof_reach hR₀ hr with ⟨v₁, hv₁, hR₁⟩ | ⟨us, vs, hus, hvs, hsw, hrs⟩
    · obtain ⟨b', v₂, hv₂, hb, hR₂⟩ := h.move u₁ v₁ true u₂ hR₁ hm
      rw [hb rfl] at hv₂
      exact ⟨v₁, v₂, hv₁, hv₂, u₂, hR₂, hi₂, (hu₀.trans hr).trans (Reach.move hm),
        (hr₀.trans hv₁).trans (Reach.move hv₂)⟩
    · exact (hex ⟨us, vs, hu₀.trans hus, hr₀.trans hvs, hsw,
        Inf.of_reach hrs (Inf.of_move hm hi₂)⟩).elim

end Lead

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_names_of_reach {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') : u.1 ⊆ u'.1 := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ ht ih =>
    refine ih.trans ?_
    rcases ht with hs | ⟨b, hm⟩
    · cases hs with
      | mk hF hs hd => exact Finset.subset_union_left.trans Finset.subset_union_left
    · cases hm with
      | mk hF hmE hmv hfit hd => exact Finset.subset_union_left.trans Finset.subset_union_left

variable [MulAction (FinPerm 𝔸) E.Q]

omit [Infinite 𝔸] in
theorem Shown.proof_upTo {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {d : Bool} (h : Shown Φ d)
    (D : Finset 𝔸) : Shown (UpTo D Φ) d := by
  refine ⟨?_, fun hd σ' σ'' q' => ?_⟩
  · rintro σ' q' ⟨π, hπ, hΦ⟩
    rcases h.1 (π • σ') (π • q') hΦ with he | hall
    · refine Or.inl ?_
      rw [Cfg.smul_pool, FMap.smul_dom] at he
      exact Finset.map_eq_empty.1 he
    · exact Or.inr fun σ'' => ⟨π, hπ, hall (π • σ'')⟩
  · rintro ⟨π, hπ, hΦ⟩
    exact ⟨π, hπ, h.2 hd (π • σ') (π • σ'') (π • q') hΦ⟩

omit [Infinite 𝔸] in
theorem UpTo.proof_mono {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {D D' : Finset 𝔸} (hD : D ⊆ D')
    {x : Cfg 𝔸 S W Fml X × E.Q} (h : UpTo D' Φ x) : UpTo D Φ x := by
  obtain ⟨π, hπ, hΦ⟩ := h
  exact ⟨π, fun a ha => hπ a (hD ha), hΦ⟩

omit [Infinite 𝔸] in
theorem UpTo.proof_upTo {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {D D' : Finset 𝔸} (hD : D ⊆ D')
    {x : Cfg 𝔸 S W Fml X × E.Q} (h : UpTo D' (UpTo D Φ) x) : UpTo D Φ x := by
  obtain ⟨ρ, hρ, π, hπ, hΦ⟩ := h
  refine ⟨π * ρ, fun a ha => ?_, ?_⟩
  · rw [FinPerm.mul_apply, hρ a (hD ha), hπ a ha]
  · rw [mul_smul]
    exact hΦ

namespace ShLe

variable {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem proof_of_poolLe (h : PoolLe M sem E D σ σ' q) : ShLe M sem E (D, σ, q) (D, σ', q) where
  fin Φ d hΦ hf := by
    obtain ⟨⟨Dw, σw, qw⟩, hr, hw, hd⟩ := hf
    have h1 : ∀ x : Cfg 𝔸 S W Fml X × E.Q, Φ x → UpTo D Φ x := fun x hx =>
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
    (h : ShLe M sem E (D, σ, q) (D, σ', q)) (hK : Known E D σ' q) : PoolLe M sem E D σ σ' q := by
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

theorem proof_fewer (h : ShLe M sem E u (D, σ, q)) (hD : D' ⊆ D) : ShLe M sem E u (D', σ, q) where
  fin Φ d hΦ hf :=
    (fewer_sim (M := M) (sem := sem) (E := E)).fin (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2)
      (fun _ _ hR hx => by rw [hR.2]; exact hx) (v := (D', σ, q)) ⟨hD, rfl⟩ (h.fin Φ d hΦ hf)
  inf hi := (fewer_sim (M := M) (sem := sem) (E := E)).inf
    (R := fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) (v := (D', σ, q)) ⟨hD, rfl⟩ (h.inf hi)

theorem proof_more (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hD : D ⊆ D') : ShLe M sem E (D, σ, q) (D', σ, q) := by
  have hR₀ : MoreRel E D D' (D, σ, q) (D', σ, q) := by
    refine ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩
    show (D', σ, q) = (D.map (1 : FinPerm 𝔸).toEmbedding ∪ D', (1 : FinPerm 𝔸) • σ,
      (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul, Finset.union_eq_right.2 hD]
  have hS := more_sim (M := M) hW hE hsem hK.env D'
  refine ⟨fun Φ d hΦ hf => hS.fin (fun x y hR hx => ?_) hR₀ hf, fun hi => hS.inf hR₀ hi⟩
  obtain ⟨-, -, π, hπ, rfl⟩ := hR
  refine ⟨π⁻¹, fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha), ?_⟩
  show Φ (π⁻¹ • (π • x.2.1, π • x.2.2))
  rw [Prod.smul_mk, inv_smul_smul, inv_smul_smul]
  exact hx

theorem proof_of_runsFirst {Y : Type u} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (h : RunsFirst M sem E s D σ q c k)
    (hle : ∀ D₁ y p', TRun M sem E s k c (D, σ, q) y (D₁, σ.setThr s (k y) p', q) →
      ShLe M sem E (D₁, σ.setThr s (k y) p', q) v) : ShLe M sem E (D, σ, q) v where
  fin Φ d hΦ hf := by
    obtain ⟨D₁, y, p', hrun, hf'⟩ := h.1 Φ d hΦ.1 hΦ.2 hf
    exact ((hle D₁ y p' hrun).fin (UpTo D Φ) d (hΦ.proof_upTo D) hf').mono fun _ hx =>
      UpTo.proof_upTo (proof_names_of_reach hrun.srun.reach) hx
  inf hi := by
    obtain ⟨D₁, y, p', hrun, hi'⟩ := h.2 hi
    exact (hle D₁ y p' hrun).inf hi'

theorem proof_of_lead
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).Lead (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (hSw : ∀ u v, Sw u v → ShLe M sem E u v) (hR : R u v) : ShLe M sem E u v where
  fin Φ d hΦ hf := by
    obtain ⟨x, hr, hx, hd⟩ := hf
    rcases h.proof_reach hR hr with ⟨v', hv', hR'⟩ | ⟨u₁, v₁, hu₁, hv₁, hsw, hr₁⟩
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
          exact (Sys.Fin.of_reach hv' ((hSw _ _ (h.step _ _ _ hR' hs)).fin Φ true hΦ
            ⟨x₁, Sys.Reach.refl _, hx₁, fun _ => hd₁⟩)).mono fun _ hy =>
              hy.proof_mono (proof_names_of_reach (hr.trans (Sys.Reach.step hs)))
    · exact (Sys.Fin.of_reach hv₁ ((hSw _ _ hsw).fin Φ d hΦ ⟨x, hr₁, hx, hd⟩)).mono
        fun _ hy => hy.proof_mono (proof_names_of_reach hu₁)
  inf hi := by
    rcases h.proof_inf hR hi with hi' | ⟨u₁, v₁, -, hv₁, hsw, hi₁⟩
    · exact hi'
    · exact Sys.Inf.of_reach hv₁ ((hSw _ _ hsw).inf hi₁)

end ShLe

end Pool

end SSA
