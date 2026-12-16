module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Commute

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)
variable (v : V Γ) {P : Assn (model N) Γ} {γ : (model N).env Γ} {w : Heap N}

@[expose] def put : Tm sig .pure (X :: Γ) (sig.esrc .write) :=
  .pair (.var .z) v.wk

@[expose] def fill : T Γ X :=
  .op .alloc zero (.op .write (put v) (.app .stoup (.var (.s .z))))

theorem write_ok : SEOp.write ≠ .ch := fun h => by cases h

private theorem fill_block : Block X 2 1 (realize (model N) (fill v)) :=
  .op .alloc zero alloc_ok (.op .write (put v) write_ok (.jump (d := 0) (n := 0) _))

private theorem beta (t : T (X :: Γ) A) :
    LEqv (.slet (.lam t) (fill v)) (.op .alloc zero (.op .write (put v) t.wk)) := by
  refine .trans (.slet_beta _ _) (.op_congr (S := sig) .alloc (.refl _)
    (.op_congr (S := sig) .write (.refl _) (.trans (.arr_beta _ _) ?_)))
  apply equal
  change ((t.ren Ren.wk.lift).ren Ren.wk.lift).subst₁ (.var (.s .z)) = t.ren Ren.wk
  rw [LTm.subst₁, LTm.ren_ren, LTm.subst_ren, ← LTm.subst_ofRen]
  congr 1
  funext D x
  cases x <;> rfl

private theorem write_exit (x : N) :
    (model N).M.Exits ((model N).act .write ((model N).val (put v) (γ, x))) (w.set x (.num 0))
      ∅ .unit (w.set x ((model N).val v γ)) := by
  have eq : (w.set x (.num 0)).set x ((model N).val v γ) = w.set x ((model N).val v γ) := by
    apply Heap.ext_val
    funext y
    by_cases e : y = x <;> simp [Heap.set_val, e]
  have arg : (model N).val (put v) (γ, x) = (x, (model N).val v γ) := by
    simp only [put, Model.val, Model.var]
    rw [val_wk (K := X) v γ x]
  rw [arg]
  exact Existing.Proofs.act_exits (by rw [SSA.Std.step_write, Heap.set_dom, ite_eq_left (Finset.mem_insert_self ..), eq]; rfl)

private theorem fill_eq : Eql P (realize (model N) (emit .alloc v)) (realize (model N) (fill v)) := by
  refine Core.one (emit_block alloc_ok) (fill_block v) le_rfl ?_
  intro γ w _
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp w ∪ supp γ : Finset N)
  obtain ⟨hw, hg⟩ := not_or.mp (Finset.mem_union.not.mp hx)
  have hd := Finset.disjoint_singleton_left.mpr hg
  have hl := last_run alloc_ok (Core.Proofs.alloc v hw hg) hd (.var .z)
  have hr := step_run alloc_ok (zero_exit hw hg) hd
    (last_run write_ok (write_exit (γ := γ) (w := w) v x) (Finset.disjoint_empty_left _) (.var (.s .z)))
  simp only [Finset.union_empty, Model.val, Model.var] at hl hr
  exact compare_runs (emit_block alloc_ok) (fill_block v) hl hr rfl

theorem delay {r : R N (X :: Γ) A} {d n : ℕ} (hr : Block A d n r) (hp : Exact P)
    (ok : Safe P (.op .alloc v r)) :
    Eql P (.op .alloc v r) (.op .alloc zero (.op .write (put v) r.wk)) := by
  obtain ⟨t, _, rfl⟩ := hr.real
  rw [TypedCompleteness.Proofs.realize_wk]
  exact inline (emit_block alloc_ok) (fill_block v) hr (factor (f := .alloc) v t)
    (beta v t) hp (fill_eq v) (typed (.op .alloc v alloc_ok hr) ok)

end SSA.TypedCompleteness.Reserve.Proofs
