module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Inst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem smul_eq_num {π : FinPerm 𝔸} {v : Val 𝔸} {n : ℕ} :
    π • v = Val.num n ↔ v = Val.num n := by
  cases v with
  | num m => exact Iff.rfl
  | name a =>
    constructor
    · intro h
      rw [Val.smul_name] at h
      cases h
    · intro h
      cases h

omit [Infinite 𝔸] in
theorem proof_iapp_smul (π : FinPerm 𝔸) (Q : IFam 𝔸) (v : Val 𝔸) :
    iapp (π • Q) (π • v) = π • iapp Q v := by
  cases Q with
  | lock c =>
    rw [IFam.smul_lock]
    by_cases h0 : v = Val.num 0
    · subst h0
      rw [Val.smul_num, iapp_zero, iapp_zero]
      rfl
    · by_cases h1 : v = Val.num 1
      · subst h1
        rw [Val.smul_num, iapp_one, iapp_one]
        rfl
      · rw [iapp_other c h0 h1, iapp_other (π c) (fun h => h0 (smul_eq_num.1 h))
          (fun h => h1 (smul_eq_num.1 h))]
        rfl

theorem proof_ptsTo_smul {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml] (π : FinPerm 𝔸) {l : 𝔸}
    {v : Val 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} (hp : p ∈ ptsTo Fam Fml l v V) :
    π • p ∈ ptsTo Fam Fml (π l) (π • v) (π • V) := by
  obtain ⟨h, h1, h2, h3, rfl⟩ := hp
  refine ⟨π • h, ?_, ?_, ?_, smul_hpt π l h⟩
  · rw [Hist.lastVal_smul, h1]
  · rw [Hist.lastVw_smul]
    exact RA.View.smul_le h2
  · rw [Hist.lastTs_smul, RA.View.smul_ts_apply]
    exact h3

theorem proof_atTok_smul {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml] (π : FinPerm 𝔸) {q : ℚ}
    {l : 𝔸} {Q : Fam} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} (hp : p ∈ atTok Fml q l Q V) :
    π • p ∈ atTok Fml q (π l) (π • Q) (π • V) := by
  obtain ⟨c, h1, h2, h3, rfl⟩ := hp
  refine ⟨π • c, h1, by rw [ACell.smul_fam, h2], ?_, smul_acell π l c⟩
  rw [ACell.smul_t0, RA.View.smul_ts_apply]
  exact h3

theorem proof_isem_smul (π : FinPerm 𝔸) (φ : IFml 𝔸) (V : RA.View 𝔸)
    (p : APart 𝔸 (IFam 𝔸) (IFml 𝔸)) (hp : p ∈ isem φ V) : π • p ∈ isem (π • φ) (π • V) := by
  cases φ with
  | bit c =>
    obtain ⟨b, hb, hp⟩ := hp
    refine ⟨b, hb, ?_⟩
    have := proof_ptsTo_smul π hp
    rwa [smul_eq_of_fixes_supp (x := b) (π := π) (by
      rcases hb with rfl | rfl <;> intro a ha <;> rw [Val.supp_num] at ha <;>
        exact (Finset.notMem_empty a ha).elim)] at this
  | emp =>
    obtain rfl : p = emp := hp
    exact NomSepAlg.smul_emp π
  | bot => exact hp.elim
  | tok q k Q => exact proof_atTok_smul π hp

theorem proof_isem_mono : (isem (𝔸 := 𝔸)).Mono := fun φ V V' h => by
  cases φ with
  | bit c => exact bitAt_mono c V V' h
  | emp => exact subset_rfl
  | bot => exact subset_rfl
  | tok q k Q => exact atTok_mono q k Q V V' h

section Closed

variable {X : Type} [Nominal 𝔸 X]

theorem proof_closed_not_faults {c : Tree (thrSigF 𝔸 (IFml 𝔸) (asig 𝔸)).R X}
    {B : X → VAssn 𝔸 (IFam 𝔸) (IFml 𝔸)}
    (h : Protocols.ATriple isem iapp ∅ (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) c B) (m : Mem 𝔸) (V : RA.View 𝔸) :
    ¬ RPoolFaults (mach 𝔸) (St.init (Tree.forget c), Views.init V) m :=
  Protocols.aSafe_not_faults (D := supp (wholeOf m) ∪ supp V) (fun _ _ _ => subset_rfl)
    (fun _ _ _ => subset_rfl)
    (h.safe (Sp := fun _ => ∅) (Finset.empty_subset _) Finset.subset_union_right ⟨trivial, rfl⟩)
    (join_comm (join_emp (wholeOf m))) rfl rfl rfl Finset.subset_union_left

theorem proof_closed_exits {c : Tree (thrSigF 𝔸 (IFml 𝔸) (asig 𝔸)).R X}
    {B : X → VAssn 𝔸 (IFam 𝔸) (IFml 𝔸)}
    (h : Protocols.ATriple isem iapp ∅ (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) c B) {m m' : Mem 𝔸}
    {V V' : RA.View 𝔸} {N : Finset 𝔸} {x : X}
    (hx : RPoolExitsV (mach 𝔸) (St.init (Tree.forget c), Views.init V) m N x V' m') :
    ∃ (N₁ : Finset 𝔸) (x₁ : X) (V₁ : RA.View 𝔸) (m₁ : Mem 𝔸) (p₁ : APart 𝔸 (IFam 𝔸) (IFml 𝔸)),
      Res.mk N (x, V', m') = Res.mk N₁ (x₁, V₁, m₁) ∧ p₁ ∈ B x₁ V₁ := by
  obtain ⟨N₁, x₁, V₁, m₁, D₁, p₁, heq, -, hQ⟩ :=
    aSafe_exits (D := supp (wholeOf m) ∪ supp V) (fun _ _ _ => subset_rfl)
      (fun _ _ _ => subset_rfl)
      (h.safe (Sp := fun _ => ∅) (Finset.empty_subset _) Finset.subset_union_right
        ⟨trivial, rfl⟩)
      (join_comm (join_emp (wholeOf m))) rfl rfl rfl Finset.subset_union_left hx
  exact ⟨N₁, x₁, V₁, m₁, p₁, heq, hQ⟩

theorem proof_bit_of_res {N N₁ : Finset 𝔸} {x x₁ : Val 𝔸} {V V₁ : RA.View 𝔸} {m m₁ : Mem 𝔸}
    (heq : Res.mk N (x, V, m) = Res.mk N₁ (x₁, V₁, m₁))
    (hx : x₁ = Val.num 0 ∨ x₁ = Val.num 1) : x = Val.num 0 ∨ x = Val.num 1 := by
  obtain ⟨π, h, -⟩ := Res.mk_eq_mk.1 heq
  have e : π • x = x₁ := congrArg Prod.fst h
  rcases hx with rfl | rfl
  · exact Or.inl (smul_eq_num.1 e)
  · exact Or.inr (smul_eq_num.1 e)

end Closed

end Atomic

end RAV

end SSA
