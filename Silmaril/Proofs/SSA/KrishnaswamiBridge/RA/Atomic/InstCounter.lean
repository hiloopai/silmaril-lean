module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.InstCounter.Thms
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Inst.Thms
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.Counter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/InstCounter.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic.Counting

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_counterFam :
    CounterFam (isem (𝔸 := 𝔸)) iapp IFam.counter (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) where
  step n V p hp := by
    obtain ⟨a, b, hj, ⟨-, rfl⟩, hb⟩ := hp
    obtain rfl : b = emp := hb
    obtain rfl := join_func hj (join_emp emp)
    rfl
  nat x hx := by
    cases x with
    | num n => exact ⟨n, rfl⟩
    | name a =>
      obtain ⟨V, p, hp⟩ := hx
      exact hp.elim
  mono := vpure_mono True

theorem proof_counter_precise (u : Val 𝔸) : RPrecise (isem (𝔸 := 𝔸)) (iapp IFam.counter u) := by
  cases u with
  | num n =>
    intro V z p p' hp hp' _ _
    obtain rfl : p = emp := hp
    obtain rfl : p' = emp := hp'
    rfl
  | name a => exact fun V z p p' hp _ _ _ => hp.elim

theorem proof_counterUse_triple_inst :
    Protocols.ATriple (isem (𝔸 := 𝔸)) iapp ∅ (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) (counterUse (IFml 𝔸))
      fun x _ => {_p | ∃ n : ℕ, x = Val.num n} :=
  (proof_counterFam.counterUse_triple isem_mono proof_counter_precise).conseq subset_rfl
    (fun V p hp => by
      obtain ⟨-, rfl⟩ := hp
      exact ⟨emp, emp, join_emp emp, rfl, emp, emp, join_emp emp, ⟨trivial, rfl⟩, trivial, rfl⟩)
    fun _ _ => subset_rfl

theorem proof_countFam (c : 𝔸) :
    CounterFam (isem (𝔸 := 𝔸)) iapp (IFam.count c) (ptsTo (IFam 𝔸) (IFml 𝔸) c (Val.num 0)) where
  step n V p hp := by
    obtain ⟨a, b, hj, ha, hb⟩ := hp
    match n with
    | 0 =>
      rw [iapp_count_zero] at hb
      obtain rfl : b = emp := hb
      obtain rfl := join_func hj (join_emp a)
      rw [iapp_count_one]
      exact ha
    | 1 =>
      rw [iapp_count_one] at hb
      exact (ptsTo_excl ha hb hj).elim
    | n + 2 =>
      rw [iapp_count_other c (by simp) (by simp)] at hb
      exact hb.elim
  nat x hx := by
    cases x with
    | num n => exact ⟨n, rfl⟩
    | name a =>
      obtain ⟨V, p, hp⟩ := hx
      rw [iapp_count_other c (by simp) (by simp)] at hp
      exact hp.elim
  mono := ptsTo_mono c _

theorem proof_count_precise (c : 𝔸) (u : Val 𝔸) : RPrecise (isem (𝔸 := 𝔸)) (iapp (IFam.count c) u) := by
  intro V z p p' hp hp' hs hs'
  by_cases h0 : u = Val.num 0
  · subst h0
    rw [iapp_count_zero] at hp hp'
    obtain rfl : p = emp := hp
    obtain rfl : p' = emp := hp'
    rfl
  · by_cases h1 : u = Val.num 1
    · subst h1
      rw [iapp_count_one] at hp hp'
      exact ptsTo_precise hp hp' hs hs'
    · rw [iapp_count_other c h0 h1] at hp
      exact hp.elim

theorem proof_countUse_triple_inst :
    Protocols.ATriple (isem (𝔸 := 𝔸)) iapp ∅ (vpure 𝔸 (IFam 𝔸) (IFml 𝔸) True) (countUse (IFml 𝔸))
      fun x _ => {_p | ∃ n : ℕ, x = Val.num n} := by
  refine Protocols.ATriple.bind (M := fun c => ptsTo (IFam 𝔸) (IFml 𝔸) c (Val.num 0)) ?_
    (Protocols.ATriple.alloc (by rw [Val.supp_num])) fun c => ?_
  · intro π _ c
    exact smul_counterOnce π
  · refine ((proof_countFam c).counterOnce_triple isem_mono (proof_count_precise c)).conseq subset_rfl
      (fun V p hp => ⟨emp, p, join_comm (join_emp p), ?_, hp⟩) fun _ _ => subset_rfl
    rw [iapp_count_zero]
    rfl

end Atomic.Counting

end RAV

end SSA
