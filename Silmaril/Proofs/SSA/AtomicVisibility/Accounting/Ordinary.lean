module

public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Pool

public section

namespace SSA.AtomicVisibility.Accounting.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}

theorem ordinary {k : (Atomic.asig A).Kind} {v : (Atomic.asig A).Arg k}
    {b : (Atomic.asig A).Ret k} {V U : RA.View A} {B : Finset A} {m n : Mem A}
    (none : Protocols.atFam semR app k = none)
    (step : (Atomic.mach A).ActStep ⟨k, (v, V)⟩ m B (b, U) n) :
    n.dom ⊆ m.dom ∪ B := by
  rcases k with k | k
  swap
  · cases k <;> cases none
  change (RAV.mach A).ActStep ⟨k, (v, V)⟩ m B (b, U) n at step
  obtain ⟨O, hs, hm, hd, _⟩ := step
  have ok := hs.trans_ne (Option.some_ne_none _)
  cases k with
  | read =>
    obtain ⟨_, e, _⟩ := RAV.read_ne_none ok
    obtain ⟨_, _, _, _, rfl⟩ := RAV.read_mem e hs hm hd
    exact Finset.subset_union_left
  | write =>
    obtain ⟨k, v⟩ := v
    obtain ⟨_, e, _⟩ := RAV.write_ne_none ok
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := RAV.write_mem e hs hm hd
    rw [wr, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some e)]
    exact Finset.subset_union_left
  | alloc =>
    change A at b
    change Val A at v
    obtain ⟨rfl, _, _, _, _, _, _, rfl⟩ := RAV.alloc_mem hs hm hd
    rw [wr, FMap.dom_insert, Finset.union_singleton]
  | free =>
    change A at v
    obtain ⟨_, e, _⟩ := RAV.free_ne_none ok
    obtain ⟨_, _, _, rfl⟩ := RAV.free_mem e hs hm hd
    rw [FMap.dom_erase]
    exact (Finset.erase_subset ..).trans Finset.subset_union_left
  | flip =>
    obtain ⟨_, _, rfl⟩ := RAV.flip_mem hs hm hd
    exact Finset.subset_union_left

theorem ordinary_mass {p z f : APart A Fam Fml} {p' z' : CMem A Fam}
    (before : Join p f z) (after : Join p' f.1 z') (cells : z'.2 = z.1.2)
    {a : A} (dom : a ∈ z'.1.dom → a ∈ z.1.1.dom) (u : Axis Fam Fml) :
    mass a u (p', p.2) ≤ mass a u p := by
  have j : Join (p', p.2) f (z', z.2) := ⟨after, before.2⟩
  suffices h : mass a u (z', z.2) ≤ mass a u z by
    rw [mass_add a u j, mass_add a u before] at h
    linarith
  cases u <;> simp only [mass, cells, le_refl]
  by_cases h : a ∈ z'.1.dom
  · simp [h, dom h]
  · simp only [h, ↓reduceIte]
    split <;> simp

end SSA.AtomicVisibility.Accounting.Proofs
