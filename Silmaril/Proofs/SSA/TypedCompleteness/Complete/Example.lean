module

public import Silmaril.Proofs.SSA.TypedCompleteness.Complete.Theorem

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Complete.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}


open Reserve (zero)
open Reserve.Proofs (X Run alloc_ok zero_exit step_run last_run compare_runs)
open ChainEquations.Proofs (supp_push)

private def ptr : Tm sig .pure (X :: Γ) (.base .val) := Tm.pop (S := sig) .ptr (.var .z)

private def store : Tm sig .pure (X :: X :: Γ) (sig.esrc .write) :=
  .pair (.var (.s .z)) ptr

private theorem ptr_val (γ : (model N).env Γ) (x : N) : (model N).val ptr (γ, x) = Val.name x := by
  simp only [ptr, Model.val, Model.var]
  rfl

variable {γ : (model N).env Γ} {x y : N} {w : Heap N}

private theorem fresh (hx : x ∉ supp γ ∪ supp w) (hne : x ≠ y) :
    x ∉ supp (𝔸 := N) ((γ, y) : (model N).env (X :: Γ)) ∧ x ∉ supp (w.set y (.num 0)) := by
  obtain ⟨hg, hw⟩ := not_or.mp (Finset.mem_union.not.mp hx)
  rw [supp_push]
  have h := Heap.supp_set_subset w y (.num 0)
  rw [Val.supp_num, Finset.union_empty] at h
  exact ⟨by simp [hne, hg], fun e => (Finset.mem_insert.mp (h e)).elim hne hw⟩

private theorem write_ok : SEOp.write ≠ .ch := fun h => by cases h

private theorem store_exit (hne : x ≠ y) :
    (model N).M.Exits ((model N).act .write ((model N).val store ((γ, y), x)))
      ((w.set y (.num 0)).set x (.num 0)) ∅ .unit ((w.set x (.num 0)).set y (.name x)) := by
  have ha : (model N).val store ((γ, y), x) = (y, Val.name x) := by
    simp only [store, Model.val, Model.var]
    rw [ptr_val (Γ := X :: Γ) (γ, y) x]
  rw [ha, Heap.set_comm _ hne.symm]
  let q := w.set x (.num 0)
  have e : (q.set y (.num 0)).set y (.name x) = q.set y (.name x) := by
    apply Heap.ext_val
    funext z
    by_cases h : z = y <;> simp [Heap.set_val, h]
  exact Existing.Proofs.act_exits (by
    rw [SSA.Std.step_write, Heap.set_dom, ite_eq_left (Finset.mem_insert_self ..)]
    rw [show ((w.set x (.num 0)).set y (.num 0)).set y (.name x) = _ from e]
    rfl)

theorem linked (P : Assn (model N) Γ) :
    Der (specs N) (effects N) (.eqReg (.arr X .top .one)
      (realize (model N) nodeFirst) (realize (model N) headFirst) P) := by
  have l : Block X 2 2 (realize (model N) (nodeFirst (Γ := Γ))) :=
    .op .alloc _ alloc_ok (.op .alloc _ alloc_ok (.jump (d := 0) (n := 0) _))
  have r : Block X 3 2 (realize (model N) (headFirst (Γ := Γ))) :=
    .op .alloc _ alloc_ok (.op .alloc _ alloc_ok (.op .write _ write_ok (.jump (d := 0) (n := 0) _)))
  refine (permissive_iff l r).mpr ?_
  intro γ w _
  let D := supp (𝔸 := N) γ ∪ supp w
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset D
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x D)
  obtain ⟨hne, hy⟩ := not_or.mp (Finset.mem_insert.not.mp hy)
  change y ≠ x at hne
  obtain ⟨hxg, hxw⟩ := not_or.mp (Finset.mem_union.not.mp hx)
  obtain ⟨hyg, hyw⟩ := not_or.mp (Finset.mem_union.not.mp hy)
  obtain ⟨hxg', hxw'⟩ := fresh hx hne.symm
  obtain ⟨hyg', hyw'⟩ := fresh hy hne
  have hl := step_run alloc_ok (zero_exit hxw hxg) (Finset.disjoint_singleton_left.mpr hxg)
    (last_run alloc_ok (Core.Proofs.alloc ptr hyw' hyg') (Finset.disjoint_singleton_left.mpr hyg') (.var .z))
  have ht := last_run write_ok (store_exit (γ := γ) (w := w) hne.symm)
    (Finset.disjoint_empty_left _) (.var (.s (.s .z)))
  have hr := step_run alloc_ok (zero_exit hyw hyg) (Finset.disjoint_singleton_left.mpr hyg)
    (step_run alloc_ok (zero_exit hxw' hxg') (Finset.disjoint_singleton_left.mpr hxg') ht)
  rw [ptr_val] at hl
  simp only [Model.val, Model.var, Finset.union_empty] at hl hr
  exact compare_runs l r hl hr (by rw [Finset.union_comm])

end SSA.TypedCompleteness.Complete.Proofs
