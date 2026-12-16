module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Inst.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Inst.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.Counting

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
  | counter => cases v <;> rfl
  | count c =>
    rw [IFam.smul_count]
    by_cases h0 : v = Val.num 0
    · subst h0
      rw [Val.smul_num, iapp_count_zero, iapp_count_zero]
      rfl
    · by_cases h1 : v = Val.num 1
      · subst h1
        rw [Val.smul_num, iapp_count_one, iapp_count_one]
        rfl
      · rw [iapp_count_other c h0 h1, iapp_count_other (π c) (fun h => h0 (smul_eq_num.1 h))
          (fun h => h1 (smul_eq_num.1 h))]
        rfl
  | msg x =>
    rw [IFam.smul_msg]
    by_cases h1 : v = Val.num 1
    · subst h1
      rw [Val.smul_num, iapp_msg_one, iapp_msg_one]
      rfl
    · rw [iapp_msg_other x h1, iapp_msg_other (π x) fun h => h1 (smul_eq_num.1 h)]
      rfl

theorem proof_isem_smul (π : FinPerm 𝔸) (φ : IFml 𝔸) (V : RA.View 𝔸)
    (p : APart 𝔸 (IFam 𝔸) (IFml 𝔸)) (hp : p ∈ isem φ V) : π • p ∈ isem (π • φ) (π • V) := by
  induction φ generalizing p with
  | bit c =>
    obtain ⟨b, hb, hp⟩ := hp
    refine ⟨b, hb, ?_⟩
    have := ptsTo_smul π hp
    rwa [smul_eq_of_fixes_supp (x := b) (π := π) (by
      rcases hb with rfl | rfl <;> intro a ha <;> rw [Val.supp_num] at ha <;>
        exact (Finset.notMem_empty a ha).elim)] at this
  | pts c v => exact ptsTo_smul π hp
  | emp =>
    obtain rfl : p = emp := hp
    exact NomSepAlg.smul_emp π
  | bot => exact hp.elim
  | tok q k Q => exact atTok_smul π hp
  | star A B ihA ihB =>
    obtain ⟨a, b, hj, ha, hb⟩ := hp
    exact ⟨π • a, π • b, NomSepAlg.join_smul π hj, ihA a ha, ihB b hb⟩

theorem proof_isem_mono : (isem (𝔸 := 𝔸)).Mono := fun φ => by
  induction φ with
  | bit c => exact bitAt_mono c
  | pts c v => exact ptsTo_mono c v
  | emp => exact fun _ _ _ => subset_rfl
  | bot => exact fun _ _ _ => subset_rfl
  | tok q k Q => exact atTok_mono q k Q
  | star A B ihA ihB => exact vstar_mono ihA ihB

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

end Closed

end Atomic.Counting

end RAV

end SSA
