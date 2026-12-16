module

public import Silmaril.SSA.MixedSafety.Counter.Defs
public import Silmaril.SSA.MixedSafety.After.Thms
public import Silmaril.SSA.MixedSafety.Heap.Thms

public section
namespace Silmaril.Proofs.SSA.MixedSafety
open Silmaril.SSA.MixedSafety
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.RAV.Atomic.Counting
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {l : 𝔸} {m m' : Mem 𝔸} {V V' : RA.View 𝔸} {D : Finset 𝔸} {v : Val 𝔸}

/-- A real heap lookup, including absence. Cells do not affect it. -/
theorem lookup_read (l : 𝔸) (w : State 𝔸 (IFam 𝔸)) : read (lookup l) w = w.1.val l := by
  obtain ⟨h, c⟩ := w
  unfold lookup
  erw [liftHeap_read]
  apply Option.ext
  intro v
  rw [read_some]
  constructor
  · rintro ⟨_, r, p, hj, rfl⟩
    exact (Std.of_join_single hj).1
  · intro hv
    exact ⟨Std.ptValF_functional l, _, _, Std.join_erase_single hv, rfl⟩

/-- Frame the entire initial memory through the released counter, then
read the entry at l and keep that frame in the paired postcondition. -/
theorem countRead_safe (hv : (RAV.erase m).val l = some v)
    (hl : l ∈ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) :
    ASafeG (sorts 𝔸) isem iapp (countPost m v) (fun _ => ∅) D V (countRead l) (wholeOf m) := by
  have hc := countUse_triple_inst D V emp (Finset.empty_subset _) hV ⟨trivial, rfl⟩
  have framed := hc.frame (join_comm (join_emp (wholeOf m)))
  have hs := framed.weaken (Q' := framePostR
    (Atomic.retPost fun x _ => {_p | ∃ n, x = Val.num n}) (wholeOf m))
    (Sp' := fun _ => ∅) Finset.Subset.rfl
    (fun _ _ _ => subset_rfl) (by rintro _ _ _ _ ⟨_, _, h⟩; exact h)
  have hw := read_some.mp ((lookup_read l (logical (wholeOf m).1)).trans hv)
  have hp : supp (𝔸 := 𝔸) (lookup l) ⊆ D :=
    ((supp_map_subset (liftHeap (Cells 𝔸 (IFam 𝔸))) liftHeap_smul (Std.ptValF l)).trans
      (Std.supp_ptValF l)).trans (Finset.singleton_subset_iff.mpr hl)
  refine readAfter_safe (sorts 𝔸) (i := .base .val) (P := lookup l) hs hw.1
    (heap_noCell (liftHeap_only _)) hp (fun _ _ _ => subset_rfl) ?_
  rintro _ x _ _ _ ⟨t, hj, n, hn⟩
  exact ⟨v, reads_frame hw.2 (logical_join (join_comm hj.1)), t, hj, n, Prod.ext hn rfl⟩

private theorem count_good (hv : (RAV.erase m).val l = some v) (V : RA.View 𝔸) :
    ∃ D d, AGoodG (sorts 𝔸) isem iapp (countPost m v) (fun _ => ∅) emp D
      (St.init (Tree.forget (countRead l))) (Views.init V) m d (wholeOf m) := by
  let D := insert l (supp (𝔸 := 𝔸) (wholeOf m) ∪ supp V)
  have hs := countRead_safe (D := D) hv (Finset.mem_insert_self _ _)
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  exact ⟨D, initial hs (join_emp _) rfl rfl rfl
    (Finset.subset_union_left.trans (Finset.subset_insert _ _))⟩

theorem countRead_not_faults (hv : (RAV.erase m).val l = some v) (V : RA.View 𝔸) :
    ¬ RPoolFaults (pool 𝔸 (IFam 𝔸) (sorts 𝔸))
      (St.init (Tree.forget (countRead l)), Views.init V) m := by
  obtain ⟨_, _, h⟩ := count_good hv V
  exact not_faults (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) h

/-- Numbers are fixed by renaming. Every exit returns the original
number in the second component, and a number from the counter. -/
theorem countRead_exits {k : ℕ} {N : Finset 𝔸} {x : Val 𝔸 × Val 𝔸}
    (hv : (RAV.erase m).val l = some (Val.num k))
    (hx : RPoolExitsV (pool 𝔸 (IFam 𝔸) (sorts 𝔸))
      (St.init (Tree.forget (countRead l)), Views.init V) m N x V' m') :
    ∃ n, x = (Val.num n, Val.num k) := by
  obtain ⟨_, _, h⟩ := count_good hv V
  obtain ⟨_, _, _, _, _, _, eq, _, _, _, n, hn⟩ :=
    exits (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) h hx
  obtain ⟨π, he, _⟩ := Res.mk_eq_mk.mp eq
  have hx' : π • x = (Val.num n, Val.num k) := (congrArg Prod.fst he).trans hn
  exact ⟨n, smul_left_cancel π hx'⟩

end Silmaril.Proofs.SSA.MixedSafety
