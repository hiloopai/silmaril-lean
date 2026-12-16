module

public import Silmaril.Proofs.SSA.TypedCompleteness.Complete.Names
public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Commute
public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Names

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Complete.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R part)
open Reserve (Prepared zero)
open Reserve.Proofs (X Run alloc_ok step_run zero_exit)
open ChainEquations.Proofs (supp_push)

variable {r s : R N Γ A} {γ : (model N).env Γ} {w u : Heap N} {B : Finset N} {a : (model N).ty A} {n : ℕ}

theorem size (h : Path A n r γ w B a u) :
    Disjoint B (supp γ ∪ supp w) ∧ B.card = n := by
  induction h with
  | done => exact ⟨Finset.disjoint_empty_left _, rfl⟩
  | @more Γ k t γ w C a u x hx hw _ ih =>
    obtain ⟨hd, hc⟩ := ih
    rw [supp_push] at hd
    obtain ⟨hg, hv⟩ := Finset.disjoint_union_right.mp hd
    obtain ⟨hn, hg'⟩ := Finset.disjoint_insert_right.mp hg
    have sub := part (Heap.join_single (fun h => hw (Heap.dom_subset_supp w h)) (.num 0))
    exact ⟨Finset.disjoint_insert_left.mpr ⟨by simp [hx, hw],
      Finset.disjoint_union_right.mpr ⟨hg', hv.mono_right sub⟩⟩, by rw [Finset.card_insert_of_notMem hn, hc]⟩

theorem run (h : Path A n r γ w B a u) : Run r γ w B a u := by
  induction h with
  | done _ hf he => exact ⟨hf, he⟩
  | more hx hw _ ih =>
    simpa only [Finset.singleton_union] using step_run alloc_ok (zero_exit hw hx)
      (Finset.disjoint_singleton_left.mpr hx) ih

theorem path (hr : Prepared A n r) (γ : (model N).env Γ) (w : Heap N)
    (ok : ¬ (model N).M.Faults (r.den γ) w) : ∃ B a u, Path A n r γ w B a u := by
  induction hr generalizing w with
  | done h =>
    obtain ⟨_, B, a, u, _, hb, _, he⟩ := Core.replay h γ w ∅ ok
    obtain rfl := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
    exact ⟨_, a, u, .done h ok (Core.Proofs.whole he)⟩
  | @more Γ k t _ ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp w ∪ supp γ : Finset N)
    obtain ⟨hw, hg⟩ := not_or.mp (Finset.mem_union.not.mp hx)
    have h := Machine.not_faults_cont (funSupports_cont t γ id (fun _ _ => rfl))
      ok (zero_exit hw hg) (Finset.disjoint_singleton_left.mpr hg)
    obtain ⟨C, a, u, hu⟩ := ih (γ, x) _ h
    exact ⟨insert x C, a, u, .more hg hw hu⟩

omit [Infinite N] in
theorem set_perm (π : FinPerm N) (w : Heap N) (x : N) :
    π • w.set x (.num 0) = (π • w).set (π x) (.num 0) := by
  rw [Heap.smul_set]
  rfl

theorem perm (π : FinPerm N) (h : Path A n r γ w B a u) :
    Path A n r (π • γ) (π • w) (B.map π.toEmbedding) (π • a) (π • u) := by
  induction h with
  | @done Γ d r γ w a u hr hf he =>
    rw [Finset.map_empty]
    have em : (model N).M.Equivariant := Machine.withGhost_equivariant equivariant
    have e : π • r.den γ = r.den (π • γ) := RTm.den_smul π r γ
    refine .done hr ?_ ?_
    · rwa [← e, Machine.faults_smul_iff em]
    · simpa only [e, Finset.map_empty] using he.smul em π
  | more hx hw _ ih =>
    rw [Finset.map_insert]
    rw [set_perm] at ih
    refine .more ?_ ?_ ih <;> rw [supp_smul, Finset.mem_map'] <;> assumption

theorem together_perm (π : FinPerm N) (h : Together n r s γ w) : Together n r s (π • γ) (π • w) := by
  obtain ⟨_, _, _, hr, hs⟩ := h
  exact ⟨_, _, _, perm π hr, perm π hs⟩

theorem together_iff (hr : Prepared A n r) (hs : Prepared A n s) :
    Together n r s γ w ↔ ¬ (model N).M.Faults (r.den γ) w ∧
      (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w := by
  have tr := hr.block.choose_spec
  have ts := hs.block.choose_spec
  constructor
  · rintro ⟨_, _, _, hx, hy⟩
    exact Reserve.Proofs.compare_runs tr ts (run hx) (run hy) rfl
  rintro ⟨ok, eq⟩
  obtain ⟨B, a, u, hx⟩ := path hr γ w ok
  have ho := (Core.single tr ok (run hx).2).of_out_eq eq.symm
  obtain ⟨C, b, v, hy⟩ := path hs γ w ho.1
  have e : Res.mk C (b, v) = Res.mk B (a, u) := (ho.2.2 _).mp ⟨_, _, _, (run hy).2, rfl⟩
  obtain ⟨hd, hb⟩ := size hx
  obtain ⟨hd', hc⟩ := size hy
  obtain ⟨π, hp, hm, fix⟩ := align (hc.trans hb.symm) e hd' hd
  have eg : π • γ = γ := smul_eq_of_fixes_supp fun x h => fix x (Finset.mem_union_left _ h)
  have ew : π • w = w := smul_eq_of_fixes_supp fun x h => fix x (Finset.mem_union_right _ h)
  have ea : π • b = a := congrArg Prod.fst hp
  have ev : π • v = u := congrArg Prod.snd hp
  have h := perm π hy
  rw [eg, ew, ea, ev, hm] at h
  exact ⟨B, a, u, hx, h⟩

end SSA.TypedCompleteness.Complete.Proofs
