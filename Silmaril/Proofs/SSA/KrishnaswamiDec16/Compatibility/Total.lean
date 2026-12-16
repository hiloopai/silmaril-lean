module

public import Silmaril.SSA.KrishnaswamiDec16.RA.PoolAdequacy.Thms

/-! New Silmaril proofs for Neel Krishnaswami’s history scheduler.
See `docs/ssa/guides/ssa-krishnaswami-dec16.md`. -/

public section

namespace SSA.RAV

open Nom SepAlg Pool Machine
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X]

variable (R : Over M Mem) {c : St 𝔸 S X × Views 𝔸} {m : Mem}

theorem Dec16Proofs.stuck_of_erase (hnf : ¬ RPoolFault R.MR c m) (h : PoolStuck M c.1 (R.erase m)) :
    RPoolStuck R.MR c m := by
  rcases h with h | ⟨i, k, v, κ, htr, he⟩
  · exact Or.inl h
  · refine Or.inr ⟨i, k, v, κ, htr, ?_⟩
    cases hs : R.MR.step (⟨k, (v, c.2.view i)⟩ : (S.withView 𝔸).Act) m with
    | none => exact (hnf (.base htr hs)).elim
    | some O =>
      have eq := Option.some.inj ((R.step_erase k v _ m hs).symm.trans he)
      exact congrArg some (Set.image_eq_empty.mp eq)

theorem Dec16Proofs.liftPath {σ τ : St 𝔸 S X} {w y : W} (hr : PoolReaches M σ w τ y) :
    ∀ (π : FinPerm 𝔸) (𝒱 : Views 𝔸) (m : Mem), R.erase m = π • w →
      ¬ RPoolFaults R.MR (π • σ, 𝒱) m →
      ∃ (π' : FinPerm 𝔸) (𝒱' : Views 𝔸) (m' : Mem),
        RPoolReaches R.MR (π • σ, 𝒱) m (π' • τ, 𝒱') m' ∧ R.erase m' = π' • y ∧
          ¬ RPoolFaults R.MR (π' • τ, 𝒱') m' := by
  induction hr with
  | refl => exact fun π 𝒱 m he hnf => ⟨π, 𝒱, m, .refl _ _, he, hnf⟩
  | @step σ τ υ w y z B hs _ ih =>
    intro π 𝒱 m he hnf
    have h := hs.smul R.sc_equivariant π
    let F : Finset 𝔸 := supp 𝒱 ∪ supp m
    -- Avoid names in the views and memory while fixing the current SC configuration.
    obtain ⟨ρ, hfix, hd⟩ := exists_fresh_swap (B.map π.toEmbedding) (F ∪ supp (π • σ) ∪ supp (π • w))
    have fixAt : ∀ b, b ∉ B.map π.toEmbedding → b ∈ F ∪ supp (π • σ) ∪ supp (π • w) → ρ b = b :=
      fun b h1 h2 => hfix b h1 fun h3 => Finset.disjoint_left.1 hd h3 h2
    have hσ : ρ • (π • σ) = π • σ := smul_eq_of_fixes_supp fun b hb =>
      fixAt b (fun hB => Finset.disjoint_left.1 h.disjoint_st hB hb) (by simp [hb])
    have hw : ρ • (π • w) = π • w := smul_eq_of_fixes_supp fun b hb =>
      fixAt b (fun hB => Finset.disjoint_left.1 h.disjoint_w hB hb) (by simp [hb])
    have h' := h.smul R.sc_equivariant ρ
    rw [hσ, hw, ← he, ← mul_smul ρ π τ, ← mul_smul ρ π y] at h'
    have hd' : Disjoint ((B.map π.toEmbedding).map ρ.toEmbedding) F :=
      hd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
    obtain ⟨𝒱', m', hr', he'⟩ := rpoolStep_of_poolStep R h' (not_fault_of_not_faults hnf)
      (hd'.mono_right Finset.subset_union_left) (hd'.mono_right Finset.subset_union_right)
    obtain ⟨π'', 𝒱'', m'', hl, ey, hsafe⟩ := ih (ρ * π) 𝒱' m' he' (not_faults_step hnf hr')
    exact ⟨π'', 𝒱'', m'', .step hr' hl, ey, hsafe⟩

/-- A fault-free RA pool can realise any SC deadlock up to permutation of fresh names. -/
theorem Dec16Proofs.deadlocks_of_blocked (hnf : ¬ RPoolFaults R.MR c m)
    (h : M.withSched.Blocked (run c.1) (R.erase m)) : RPoolDeadlocks R.MR c m := by
  obtain ⟨τ, y, path, stuck⟩ := poolDeadlocks_of_blocked R.sc_equivariant h
  have hl := Dec16Proofs.liftPath R path 1 c.2 m
  rw [one_smul, one_smul] at hl
  obtain ⟨π, 𝒱, m', hp, he, hnf'⟩ := hl rfl hnf
  have hb := (body_blocked_iff.mpr stuck).smul (withSched_equivariant R.sc_equivariant) π
  rw [smul_body, ← he] at hb
  exact ⟨_, _, hp, Dec16Proofs.stuck_of_erase R (not_fault_of_not_faults hnf') (body_blocked_iff.mp hb)⟩

variable {R} {σ : St 𝔸 S X} {P : Set W} {Q : Set (X × W)}

/-- The total triple on histories implies the framed total triple on the erased scheduler. -/
theorem Dec16Proofs.tripleTotal (ht : R.PoolTripleTotal σ P Q) :
    M.withSched.TripleTotal (run σ) P Q := by
  refine ⟨ht.1.triple, fun h hh g w hj => ?_⟩
  have hc : R.CurAt (R.vlift w) h (R.lift w) :=
    R.curAt_of_whole (R.cur_lift w) (by rw [R.erase_lift]; exact Sub.of_join_left hj)
  have hnf := (ht.1 h hh _ _ hc).1
  obtain ⟨hd, hb⟩ := ht.2 h hh _ _ hc
  rw [← R.erase_lift w]
  exact ⟨fun d => hd (rpoolDiverges_of_diverges R hnf d),
    fun b => hb (Dec16Proofs.deadlocks_of_blocked R hnf b)⟩
end SSA.RAV
