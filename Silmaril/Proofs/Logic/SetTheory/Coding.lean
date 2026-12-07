module

public import Silmaril.Logic.SetTheory.Coding.Defs

@[expose] public section

namespace Silmaril.Logic.SetTheory.Inductive.Coding.Proofs

open Silmaril.Logic.SetTheory.Inductive.Coding
open Formula

universe u

variable {n : Nat} (E : Fin n → ZFSet.{u})

theorem eval_isEmptyAt (x : Fin n) : (isEmptyAt x).eval E ↔ E x = ∅ := by
  simp only [isEmptyAt, eval, Fin.cons_zero, Fin.cons_succ]
  exact ⟨fun h => (ZFSet.eq_empty _).2 h, fun h a => h ▸ ZFSet.notMem_empty a⟩

theorem eval_isSuccAt (y x : Fin n) : (isSuccAt y x).eval E ↔ E y = SetTheory.succ (E x) := by
  simp only [isSuccAt, eval, Fin.cons_zero, Fin.cons_succ]
  refine ⟨fun h => ZFSet.ext fun z => ?_, ?_⟩
  · rw [h z, SetTheory.mem_succ, or_comm]
  · intro h z
    rw [h, SetTheory.mem_succ, or_comm]

theorem eval_isInductiveAt (y : Fin n) :
    (isInductiveAt y).eval E ↔ ∅ ∈ E y ∧ ∀ a ∈ E y, SetTheory.succ a ∈ E y := by
  simp only [isInductiveAt, eval, eval_isEmptyAt, eval_isSuccAt, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hs⟩
    refine ⟨he, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := hs a ha
    exact hb
  · rintro ⟨h0, hs⟩
    exact ⟨⟨∅, h0, rfl⟩, fun a ha => ⟨_, hs a ha, rfl⟩⟩

theorem omega_inductive : ∅ ∈ ZFSet.omega.{u} ∧ ∀ a ∈ ZFSet.omega.{u}, SetTheory.succ a ∈ ZFSet.omega :=
  ⟨ZFSet.omega_zero, fun _ h => SetTheory.succ_mem_omega h⟩

theorem eval_isOmegaAt (x : Fin n) : (isOmegaAt x).eval E ↔ E x = ZFSet.omega := by
  simp only [isOmegaAt, eval, eval_isInductiveAt, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨⟨h0, hs⟩, hmin⟩
    refine ZFSet.ext fun z => ⟨fun hz => ?_, fun hz => SetTheory.omega_subset_of_inductive h0 hs hz⟩
    exact hmin _ omega_inductive z hz
  · intro h
    rw [h]
    exact ⟨omega_inductive, fun y ⟨h0, hs⟩ z hz => SetTheory.omega_subset_of_inductive h0 hs hz⟩

theorem eval_isUPairAt (z a b : Fin n) : (isUPairAt z a b).eval E ↔ E z = {E a, E b} := by
  simp only [isUPairAt, eval, Fin.cons_zero, Fin.cons_succ]
  refine ⟨fun h => ZFSet.ext fun w => ?_, fun h w => ?_⟩
  · rw [h w, ZFSet.mem_pair]
  · rw [h, ZFSet.mem_pair]

theorem eval_isPairAt (p a b : Fin n) :
    (isPairAt p a b).eval E ↔ E p = ZFSet.pair (E a) (E b) := by
  simp only [isPairAt, eval, eval_isUPairAt, Fin.cons_zero, Fin.cons_succ, ZFSet.pair_eq_singleton]
  refine ⟨fun h => ZFSet.ext fun w => ?_, fun h w => ?_⟩
  · rw [h w, ZFSet.pair, ZFSet.mem_pair]
  · rw [h, ZFSet.pair, ZFSet.mem_pair]

theorem eval_isEntryAt (f i v : Fin n) :
    (isEntryAt f i v).eval E ↔ ZFSet.pair (E i) (E v) ∈ E f := by
  simp only [isEntryAt, eval, eval_isPairAt, Fin.cons_zero, Fin.cons_succ]
  exact ⟨fun ⟨_, hp, h⟩ => h ▸ hp, fun h => ⟨_, h, rfl⟩⟩

theorem eval_isNatAt (x : Fin n) : (isNatAt x).eval E ↔ ∃ m, E x = SetTheory.numeral m := by
  simp only [isNatAt, eval, eval_isOmegaAt, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨w, rfl, hx⟩
    obtain ⟨m, hm⟩ := SetTheory.mem_omega_iff.1 hx
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, hm⟩
    exact ⟨_, rfl, hm ▸ SetTheory.numeral_mem_omega m⟩

theorem holds_omegaExists : omegaExists.holds (M := ZFSet.{u}) := by
  exact ⟨ZFSet.omega, (eval_isOmegaAt _ 0).2 rfl⟩

end Silmaril.Logic.SetTheory.Inductive.Coding.Proofs
