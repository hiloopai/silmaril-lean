module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Binding

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (InRange Location)

private theorem finite_set {heap : Heap} (h : heap.Finite) (l : Location) (cell : Cell) :
    (heap.set l cell).Finite := by
  obtain ⟨support, covered⟩ := h
  refine ⟨l :: support, fun p hp => ?_⟩
  by_cases eq : p = l
  · exact List.mem_cons.mpr (.inl eq)
  · exact List.mem_cons.mpr (.inr (covered p (by simpa [Heap.set, eq] using hp)))

private theorem mem_range_locations {l p : Location} {size : Int} (h : InRange l size p) :
    p ∈ (List.range size.toNat).map (fun i : Nat => l.shift (i : Int)) := by
  obtain ⟨block, lo, hi⟩ := h
  let i := (p.offset - l.offset).toNat
  apply List.mem_map.mpr
  refine ⟨i, List.mem_range.mpr (by dsimp [i]; omega), ?_⟩
  have shift : l.offset + (i : Int) = p.offset := by dsimp [i]; omega
  cases l
  cases p
  simp_all [Location.shift]

private theorem finite_initMem {heap : Heap} (h : heap.Finite) (l : Location) (size : Int) :
    (heap.initMem l size).Finite := by
  obtain ⟨support, covered⟩ := h
  refine ⟨(List.range size.toNat).map (fun i : Nat => l.shift (i : Int)) ++ support, fun p hp => ?_⟩
  by_cases range : InRange l size p
  · exact List.mem_append_left _ (mem_range_locations range)
  · exact List.mem_append_right _ (covered p (by simpa [Heap.initMem, range] using hp))

private theorem finite_freeMem {heap : Heap} (h : heap.Finite) (l : Location) (size : Int) :
    (heap.freeMem l size).Finite := by
  obtain ⟨support, covered⟩ := h
  refine ⟨support, fun p hp => covered p ?_⟩
  by_cases range : InRange l size p
  · simp [Heap.freeMem, range] at hp
  · simpa [Heap.freeMem, range] using hp

theorem alloc_fresh {heap : Heap} {size : Int} (finite : heap.Finite) (positive : 0 < size) :
    ∃ l, HeadStep (.alloc (.lit (.int size))) heap (.lit (.loc l)) (heap.initMem l size) [] := by
  obtain ⟨support, covered⟩ := finite
  let bound := (support.map Location.block).max?.getD 0
  let base : Location := ⟨bound + 1, 0⟩
  refine ⟨base, .alloc positive fun i => ?_⟩
  by_cases present : heap (base.shift i) = none
  · exact present
  exfalso
  have live := covered (base.shift i) (Option.isSome_iff_ne_none.mpr present)
  have blockLe := List.le_max?_getD_of_mem (k := 0) (List.mem_map_of_mem (f := Location.block) live)
  change bound + 1 ≤ bound at blockLe
  omega

theorem headStep_preserves_finite {e result : Expr} {heap next : Heap} {children : List Expr}
    (step : HeadStep e heap result next children) (finite : heap.Finite) : next.Finite := by
  cases step <;> first
    | exact finite
    | exact finite_set finite _ _
    | exact finite_initMem finite _ _
    | exact finite_freeMem finite _ _

theorem headStep_preserves_closed {e result : Expr} {heap next : Heap} {children : List Expr}
    (step : HeadStep e heap result next children) (closed : e.Closed []) :
    result.Closed [] ∧ Expr.areClosed [] children = true := by
  cases step with
  | control h => exact ⟨controlStep_preserves_closed h closed, rfl⟩
  | readSc | readNa2 => exact ⟨Value_closed _, rfl⟩
  | writeNa1 =>
    exact ⟨closed, rfl⟩
  | fork => simpa [Expr.Closed, Expr.isClosed, Expr.areClosed] using closed
  | _ => exact ⟨rfl, rfl⟩

theorem headStep_not_value {e result : Expr} {heap next : Heap} {children : List Expr}
    (step : HeadStep e heap result next children) : e.toValue = none := by
  cases step with
  | control h => cases h <;> rfl
  | _ => rfl

theorem headStep_fillItem_value {frame : ContextItem} {e result : Expr}
    {heap next : Heap} {children : List Expr}
    (step : HeadStep (frame.fill e) heap result next children) : e.toValue.isSome = true := by
  cases frame
  case' binOpR _ lhs => cases lhs
  case' appR fn _ _ => cases fn
  case' writeR _ address => cases address
  case' casM address _ => cases address
  case' casR address _ => cases address
  case' freeR size => cases size
  all_goals
    simp only [ContextItem.fill, Value.toExpr] at step
    cases step
  all_goals try rfl
  all_goals try (solve | simp_all only [Option.isSome_some])
  case appL.control h =>
    cases h with
    | beta _ closed _ => simp only [Expr.toValue, dite_eq_left closed, Option.isSome_some]
  case appR.recursive.control h =>
    cases h with
    | beta values _ _ =>
      exact values _ (List.mem_append_right _ (List.mem_cons_self ..))
  all_goals
    rename_i h
    cases h <;> rfl

theorem stuck_not_headStep {heap next : Heap} {result : Expr} {children : List Expr} :
    ¬HeadStep Expr.stuck heap result next children := by
  intro h
  unfold Expr.stuck at h
  cases h with
  | control h => cases h

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS
