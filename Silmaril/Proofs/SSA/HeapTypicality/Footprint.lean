module

public import Silmaril.SSA.HeapTypicality.Blocks.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Rigidity
import Silmaril.Proofs.SSA.HeapTypicality.Occupied
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms

/-! Invert a safe heap step and reconstruct a step from the framed postcondition. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {f : SEOp}
  {a : (model N).ty (sig.esrc f)} {w : Heap N}

theorem footprint (hf : f ≠ .ch) (hs : (mach N).step ⟨f, a⟩ w ≠ none) :
    ∃ e h g, h ∈ ((specs N).sp f).pre a e ∧ Join h g w := by
  cases f with
  | read =>
    obtain ⟨v, he⟩ := SSA.Std.read_ne_none hs
    exact ⟨v, _, _, rfl, join_comm (join_erase_single he)⟩
  | write =>
    obtain ⟨l, v⟩ := a
    obtain ⟨u, he⟩ := Option.ne_none_iff_exists'.mp ((w.hdom l).1 (SSA.Std.write_ne_none hs))
    exact ⟨PUnit.unit, _, _, ⟨u, rfl⟩, join_comm (join_erase_single he)⟩
  | free =>
    obtain ⟨u, he⟩ := Option.ne_none_iff_exists'.mp ((w.hdom a).1 (SSA.Std.free_ne_none hs))
    exact ⟨PUnit.unit, _, _, ⟨u, rfl⟩, join_comm (join_erase_single he)⟩
  | alloc => exact ⟨PUnit.unit, _, _, rfl, join_comm (join_emp w)⟩
  | ch => exact (hf rfl).elim

variable {e : (model N).ty ((specs N).sp f).G} {b : (model N).ty (sig.etrg f)}
  {h h' g g' u : Heap N}

theorem uniqueRest (hh : h ∈ ((specs N).sp f).pre a e) (hj : Join h g w)
    (hh' : h' ∈ ((specs N).sp f).pre a e) (hj' : Join h' g' w) : g = g' := by
  cases f with
  | read | alloc | ch =>
    obtain rfl := hh
    obtain rfl := hh'
    exact join_cancel (join_comm hj) (join_comm hj')
  | write | free =>
    obtain ⟨_, rfl⟩ := hh
    obtain ⟨_, rfl⟩ := hh'
    exact ((of_join_single (join_comm hj)).2.2.2).trans ((of_join_single (join_comm hj')).2.2.2).symm

theorem uniquePost : (((specs N).sp f).post a e b).Subsingleton := by
  cases f with
  | read => exact fun _ h₁ _ h₂ => h₁.2.trans h₂.2.symm
  | write | free | alloc | ch => exact Set.subsingleton_singleton

theorem reconstruct (hf : f ≠ .ch) (hh : h ∈ ((specs N).sp f).pre a e) (hj : Join h g w)
    (hh' : h' ∈ ((specs N).sp f).post a e b) (hj' : Join h' g u)
    {D : Finset N} (ha : supp a ⊆ D) (hw : supp w ⊆ D)
    (hb : f = .alloc → Disjoint (supp b) D) :
    ∃ B : Finset N, B.card ≤ cost f ∧ B ⊆ supp (b, u) ∧ Disjoint B D ∧
      (mach N).step ⟨f, a⟩ w = some {Res.mk B (b, u)} := by
  cases f with
  | ch => exact (hf rfl).elim
  | read =>
    obtain rfl := hh
    obtain ⟨rfl, rfl⟩ := hh'
    obtain rfl := join_func hj' hj
    exact ⟨∅, Nat.zero_le _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      readAt standard_specified (of_join_single (join_comm hj)).1⟩
  | free =>
    obtain ⟨v, rfl⟩ := hh
    obtain rfl := hh'
    obtain rfl := join_func hj' (join_comm (join_emp g))
    obtain ⟨hv, _, _, rfl⟩ := of_join_single (join_comm hj)
    exact ⟨∅, Nat.zero_le _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      freeAt standard_specified hv⟩
  | write =>
    obtain ⟨l, v⟩ := a
    obtain ⟨v', rfl⟩ := hh
    obtain rfl := hh'
    have hjv := Heap.join_set hj (b := l) (of_join_single (join_comm hj)).2.1 v
    rw [set_single] at hjv
    obtain rfl := join_func hj' hjv
    exact ⟨∅, Nat.zero_le _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      writeAt standard_specified (of_join_single (join_comm hj)).1 v⟩
  | alloc =>
    obtain rfl := hh
    obtain rfl := join_func hj (join_comm (join_emp g))
    obtain rfl := hh'
    obtain rfl := (of_join_single (join_comm hj')).2.2.1
    change N at b
    have hd : Disjoint (supp (𝔸 := N) b) D := hb rfl
    rw [supp_name] at hd
    have hout := Finset.disjoint_left.mp hd (Finset.mem_singleton_self b)
    refine ⟨{b}, by simp [cost], ?_, hd, allocAt standard_specified _ _ _ (mt (fun h => hw h) hout)
      (mt (fun h => ha h) hout)⟩
    change {b} ⊆ supp (𝔸 := N) (b, _)
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left

end SSA.HeapTypicality.Proofs
