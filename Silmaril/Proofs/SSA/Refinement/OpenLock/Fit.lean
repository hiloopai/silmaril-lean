module

public import Silmaril.SSA.Refinement.OpenLock.Defs
import Mathlib.Tactic.NormNum

/-! Build a fitting open singleton from complementary lock shares. -/

@[expose] public section

namespace SSA.Refinement.OpenLock.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {K H : Finset A} {R : F} {ℓ t : A} {sem : F → Set (Part A W F)}

private theorem emp_slots {L I : Type*} [SepAlg L] [DecidableEq I] (s : Finset I)
    (f : I → L) (empty : ∀ i ∈ s, f i = emp) : BigJoin f s emp := by
  induction s using Finset.induction_on with
  | empty => exact .empty
  | insert i s no ih =>
    refine .insert no (ih (fun j h => empty j (Finset.mem_insert_of_mem h))) ?_
    rw [empty i (Finset.mem_insert_self ..)]
    exact join_emp _

private theorem product {p g z : Part A W F} (j : Join p g z) (c : Tree (thrSigF A F S).R X) :
    let σ := Cfg.one (table W K H R) t c p none
    BigJoin (σ.part g) σ.slots z := by
  intro σ
  have thread : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.mpr (Finset.mem_singleton_self _)
  have env : Slot.env ∈ σ.slots.erase (.thr t) := by simp
  refine BigJoin.of_take thread (BigJoin.of_take env (emp_slots _ _ ?_) (join_emp g)) ?_
  · intro i hi
    obtain ⟨ne, h⟩ := Finset.mem_erase.mp hi
    obtain ⟨nt, h⟩ := Finset.mem_erase.mp h
    cases i with
    | env => exact (ne rfl).elim
    | thr s => exact (nt (congrArg Slot.thr (Finset.mem_singleton.mp (Cfg.thr_mem_slots.mp h)))).elim
    | tok | out | ent | rest => rfl
    | lock k =>
      have hk : k ∈ K := Cfg.lock_mem_slots.mp h
      by_cases held : k ∈ H <;> simp [σ, Cfg.one, Cfg.part, table, onKeys, hk, held, LockE.part]
  · simpa [σ, Cfg.one, Cfg.part] using j

private def whole (W : Type u) [NomSepAlg A W] (K H : Finset A) (R : F) : Part A W F :=
  (emp, FMap.empty, onKeys K fun a => LCell.full (decide (a ∈ H)) R, FMap.empty)

private theorem links : Join (shares W K ∅ R) (shares W K H R) (whole W K H R) := by
  refine part_join_iff.mpr ⟨join_emp _, join_emp _, FMap.join_iff.mpr ?_, join_emp _⟩
  intro k
  by_cases hit : k ∈ K
  · simp only [shares, whole, onKeys, ite_eq_left hit, OJoin.some_iff, LCell.cjoin_iff]
    norm_num [half, LCell.full]
  · simp [shares, whole, onKeys, hit, OJoin]

theorem fits (pr : Precise sem R) (free : ∀ k ∈ K, k ∉ H → emp ∈ sem R)
    (t : A) (c : Tree (thrSigF A F S).R X) :
    Fits sem (Cfg.one (table W K H R) t c (shares W K ∅ R) none) (shares W K H R) := by
  refine ⟨whole W K H R, product links c, ?_, ?_, Finset.disjoint_empty_right _⟩
  · refine ⟨fun _ => rfl, fun k => ?_, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    by_cases key : k ∈ K <;> by_cases held : k ∈ H <;>
      simp [whole, Cfg.one, table, onKeys, key, held, LockE.isHeld]
  · refine ⟨?_, fun _ _ _ h => (by cases h), ?_⟩
    · intro k Q r h
      by_cases key : k ∈ K <;> by_cases held : k ∈ H <;> simp [Cfg.one, table, onKeys, key, held] at h
      obtain ⟨rfl, rfl⟩ := h
      exact free k key held
    · intro k e h
      by_cases hit : k ∈ K <;> simp [Cfg.one, table, onKeys, hit] at h
      subst e
      exact pr

end SSA.Refinement.OpenLock.Proofs
