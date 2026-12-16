module

public import Silmaril.Proofs.SSA.Refinement.ClosedOver.Forward
public import Silmaril.Proofs.SSA.Refinement.ClosedOver.Return

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

-- Freshen only the RA suffix. The SC run, including its indexed
-- postcondition, stays at the original start. Adapted from Neel
-- Krishnaswami, RA/Closed.lean, RInv.exitsN_avoid.
private theorem exitsN (F : Finset 𝔸) :
    ∀ (n : ℕ) (D : Finset 𝔸) (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X)
      (B : Finset 𝔸) (x : X) (V : RA.View 𝔸) (m' : Mem),
      Linked R sem Post t₀ g D c m σ → RPoolExitsN9BA R.MR n c m B x V m' →
      ∃ B₁ x₁ V₁ m₁ D' σ' pm f τ τ', Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
        RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
        RunG M sem g D σ B₁ D' σ' ∧ σ'.pool.dom = ∅ ∧
        FitsAt sem σ' g (R.erase m₁, τ') ∧ σ'.out.val t₀ = some (x₁, (R.erase pm, τ)) ∧
        (x₁, (R.erase pm, τ)) ∈ Post D' ∧ R.Cur V₁ pm ∧ Join pm f m₁ ∧
        ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f ∧ Sub q m' := by
  intro n
  induction n with
  | zero =>
    intro D c m σ B x V m' inv hn
    cases hn with
    | done hx =>
      obtain ⟨D', σ', pm, f, τ, τ', path, empty, fit, out, post, cur, split, frame⟩ := finish inv hx
      exact ⟨∅, x, _, m, D', σ', pm, f, τ, τ', rfl, .done hx, Finset.disjoint_empty_left _, path,
        empty, fit, out, post, cur, split, fun q hq hg => ⟨frame q hq hg, hq⟩⟩
  | succ n ih =>
    intro D c m σ B₀ x V m' inv hn
    cases hn with
    | @step _ _ c' _ m₀ _ B B' _ _ hs htl =>
      -- Fix the starting configuration and all free names of the result.
      let reserve := D ∪ F ∪ supp c.1 ∪ supp c.2 ∪ supp m ∪ supp (x, V, m')
      obtain ⟨ρ, fixes, away⟩ := exists_fresh_swap B reserve
      have fixed : ∀ b, b ∉ B → b ∈ reserve → ρ b = b :=
        fun b nb hb => fixes b nb fun hb' => Finset.disjoint_left.mp away hb' hb
      have hy : ρ • c.1 = c.1 := smul_eq_of_fixes_supp fun b hb =>
        fixed b (fun h => Finset.disjoint_left.mp hs.disjoint_st h hb) (by simp [reserve, hb])
      have hv : ρ • c.2 = c.2 := smul_eq_of_fixes_supp fun b hb =>
        fixed b (fun h => Finset.disjoint_left.mp hs.disjoint_views h hb) (by simp [reserve, hb])
      have hc : ρ • c = c := Prod.ext hy hv
      have fixMem : ∀ b ∈ supp m, ρ b = b := fun b hb =>
        fixed b (fun h => Finset.disjoint_left.mp hs.disjoint_mem h hb) (by simp [reserve, hb])
      have hm : ρ • m = m := smul_eq_of_fixes_supp fixMem
      have hs' := hs.smul R.equivariant ρ
      rw [hc, hm] at hs'
      have hdD : Disjoint (B.map ρ.toEmbedding) D := away.mono_right fun b hb => by simp [reserve, hb]
      have hdF : Disjoint (B.map ρ.toEmbedding) F := away.mono_right fun b hb => by simp [reserve, hb]
      obtain ⟨D₁, σ₁, pre, inv'⟩ := forward inv hs' hdD
      obtain ⟨B₂, x₂, V₂, m₂, D₂, σ₂, pm, f, τ, τ', eq, ex, hd, post, empty, fit, out,
        good, cur, split, frame⟩ := ih D₁ _ _ σ₁ _ _ _ _ inv' (htl.smul R.equivariant ρ)
      refine ⟨B.map ρ.toEmbedding ∪ B₂, x₂, V₂, m₂, D₂, σ₂, pm, f, τ, τ', ?_, .step hs' ex,
        Finset.disjoint_union_left.mpr ⟨hdF, hd⟩, pre.trans post, empty, fit, out, good, cur, split, ?_⟩
      · have same : ρ • Res.mk (B ∪ B') (x, V, m') = Res.mk (B ∪ B') (x, V, m') :=
          smul_eq_of_fixes_supp fun b hb => by
            rw [Res.supp_mk, Finset.mem_sdiff, Finset.mem_union, not_or] at hb
            exact fixed b hb.2.1 (Finset.mem_union_right _ hb.1)
        rw [← same, Res.smul_mk, Finset.map_union, ← Res.nu_mk, ← Res.nu_mk]
        exact congrArg (Res.nu (B.map ρ.toEmbedding)) eq
      · -- The same frame survives on the unrenamed run.
        intro q hq hg
        obtain ⟨kept, r, hr⟩ := frame q (step_frame inv hs' hq hg) hg
        have same : ρ • q = q := smul_eq_of_fixes_supp fun b hb => by
          obtain ⟨q', h⟩ := hq
          apply fixMem
          rw [R.w1 _ _ _ h]
          exact Finset.mem_union_right _ hb
        have h := NomSepAlg.join_smul ρ⁻¹ hr
        rw [inv_smul_smul, inv_smul_eq_iff.mpr same.symm] at h
        exact ⟨kept, _, h⟩

theorem exits {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X} {V : RA.View 𝔸}
    (inv : Linked R sem Post t₀ g D c m σ) (hex : RPoolExitsV R.MR c m B x V m') (F : Finset 𝔸) :
    ∃ B₁ x₁ V₁ m₁ D' σ' pm f τ τ', Res.mk B (x, V, m') = Res.mk B₁ (x₁, V₁, m₁) ∧
      RPoolExitsV R.MR c m B₁ x₁ V₁ m₁ ∧ Disjoint B₁ F ∧
      RunG M sem g D σ B₁ D' σ' ∧ σ'.pool.dom = ∅ ∧
      FitsAt sem σ' g (R.erase m₁, τ') ∧ σ'.out.val t₀ = some (x₁, (R.erase pm, τ)) ∧
      (x₁, (R.erase pm, τ)) ∈ Post D' ∧ R.Cur V₁ pm ∧ Join pm f m₁ ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f ∧ Sub q m' := by
  obtain ⟨n, hn⟩ := hex.exitsN
  exact exitsN F n D c m σ B x V m' inv hn

end SSA.Refinement.ClosedOver.Proofs
