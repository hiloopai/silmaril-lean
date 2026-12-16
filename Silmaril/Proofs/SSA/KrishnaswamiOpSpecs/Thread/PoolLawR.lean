module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

theorem LeR.proof_of_leS_pools (hW : NomSepAlg.W1 𝔸 W) {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : LeSRev M sem Sp D c c' p)
    (hst : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t p o q →
      Fits sem (Cfg.one T t c p o) (E.part q) →
      Known E D₁ (Cfg.one T t c p o) q → Known E D₁ (Cfg.one T t c' p o) q →
      Sound M sem E (D₁, Cfg.one T t c p o, q) → Sound M sem E (D₁, Cfg.one T t c' p o, q) →
      ∀ q', StuckAt M sem E D₁ (Cfg.one T t c p o) q q' →
        StuckAt M sem E D₁ (Cfg.one T t c' p o) q q') : LeR M sem Sp D c c' p :=
  LeR.of_leS hSp h fun E _ D₁ q t T o hD hSt hSo hF =>
    hst E D₁ q t T o hD hSt hF
      (hSt.known (h.safe.supports.mono (Finset.coe_subset.2 hD)))
      (hSt.known (h.safe'.supports.mono (Finset.coe_subset.2 hD)))
      ((h.safe.validRuns (fun _ _ _ => subset_rfl) hSp).valid hW hD hSt hSo hF).sound
      ((h.safe'.validRuns (fun _ _ _ => subset_rfl) hSp).valid hW hD hSt hSo
        (fits_one_iff.1 hF)).sound

variable [MulAction (FinPerm 𝔸) E.Q]

theorem proof_stuck_of_isim (hW : NomSepAlg.W1 𝔸 W)
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).ISim (sys M sem E) R)
    (hq : ∀ n u v, R n u v → v.2.2 = u.2.2)
    (hdead : ∀ n u v, R n u v → Sound M sem E u → Sound M sem E v →
      Known E u.1 u.2.1 u.2.2 → Known E v.1 v.2.1 v.2.2 → u.2.1.pool.dom ≠ ∅ →
      (sys M sem E).Dead u →
      ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v')
    {n : ℕ} {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hR : R n (D, σ, q) (D, σ', q))
    (hK : Known E D σ q) (hK' : Known E D σ' q) (hG : Sound M sem E (D, σ, q))
    (hG' : Sound M sem E (D, σ', q)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' := by
  rintro q' ⟨D₁, σ₁, hr, hne, hd⟩
  obtain ⟨v, m, hv, hR'⟩ := h.reach hR hr
  obtain ⟨⟨D₂, σ₂, q₂⟩, hs, hne₂, hd₂⟩ := hdead m _ v hR' (hG.reach hr) (hG'.reach hv)
    (Known.reach hW hr hK) (Known.reach hW hv hK') hne hd
  obtain rfl : q₂ = q' := (sreach_env hs).trans (hq _ _ _ hR')
  exact ⟨D₂, σ₂, hv.trans hs.reach, hne₂, hd₂⟩

theorem proof_stuck_of_sreach (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₂ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hD : D ⊆ D₂)
    (hr : (sys M sem E).SReach (D, σ', q) (D₂, σ, q)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' := by
  rintro q' ⟨D₁, σ₁, hr₁, hne, hd⟩
  have hR₀ : MoreRel E D D₂ (D, σ, q) (D₂, σ, q) := by
    refine ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩
    show (D₂, σ, q) = (D.map (1 : FinPerm 𝔸).toEmbedding ∪ D₂, (1 : FinPerm 𝔸) • σ,
      (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul, Finset.union_eq_right.2 hD]
  obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := (more_sim (M := M) hW hE hsem hK.env D₂).reach hR₀ hr₁
  exact StuckAt.of_reach_smul hW hE hsem hK' hπ (hr.reach.trans hr') hne hd

end Pool

end SSA
