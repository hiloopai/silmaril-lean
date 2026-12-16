module

public import Silmaril.SSA.ExecutionComparison.Witness.Defs

public section

namespace SSA.ExecutionComparison.Witness.Proofs

open Nom SepAlg Machine

theorem read_at (l n : ℕ) : M.Agree (read l) (Tree.ret (n == 0)) (cell l n) := by
  rintro _ rfl g w j
  have hv := Heap.join_val j (l := l) (v := .num n) (by simp [Heap.single_val])
  have hd : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (fun x : Val ℕ => (Tree.ret (isZero x) : T)) := by
    intro π _ x
    rw [Tree.smul_ret]
    cases x <;> rfl
  have e : M.step ⟨.read,l⟩ w = some {Res.mk ∅ (Val.num n, w)} := by
    change (w.val l).map _ = _
    rw [hv]; rfl
  exact out_op_bind_uniq heap_equivariant heap_noInvent (a := ⟨.read,l⟩) hd e

theorem behavioral (l : ℕ) : M.Ro (read l) (⋃ n, cell l n) := by
  intro h hh g w j
  obtain ⟨n,hc⟩ := Set.mem_iUnion.mp hh
  have t := outIs_ret (M := M) (n == 0) w
  have r : M.RoOut (Tree.ret (n == 0)) w :=
    ⟨t.1,.inr ⟨_,(t.2.2 _).mpr rfl,t.2.1,fun o e => (t.2.2 o).mp e⟩⟩
  exact r.congr (read_at l n h hc g w j).symm

private theorem forced {l n : ℕ} {b : Option Bool}
    (h : M.Agree (read l) (leaf b) (cell l n)) : b = some (n == 0) := by
  let w := Heap.single l (.num n)
  have eq := (h w rfl _ _ (join_emp _)).symm.trans (read_at l n w rfl _ _ (join_emp _))
  have a := (outIs_ret (M := M) (n == 0) w).of_out_eq eq
  cases b with
  | none => exact (a.2.1 (diverges_bot _)).elim
  | some v =>
    have j := (a.2.2 _).mp ⟨_,_,_,Exits.ret v w,rfl⟩
    exact congrArg some (congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty j).1)

theorem no_leaf (l : ℕ) : ¬ ∃ b, M.Agree (read l) (leaf b) (cell l 0 ∪ cell l 1) := by
  rintro ⟨b,h⟩
  have a := forced (n := 0) (fun x hx => h x (.inl hx))
  have c := forced (n := 1) (fun x hx => h x (.inr hx))
  cases a.symm.trans c

theorem no_existential_leaf (l : ℕ) : ¬ ∃ b, M.Agree (read l) (leaf b) (⋃ n, cell l n) := by
  rintro ⟨b,h⟩
  exact no_leaf l ⟨b, fun x hx => h x (hx.elim (Set.mem_iUnion_of_mem 0) (Set.mem_iUnion_of_mem 1))⟩

end SSA.ExecutionComparison.Witness.Proofs
