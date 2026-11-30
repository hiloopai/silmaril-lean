module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Races.Defs

import Init.Omega
import Lean.Elab.Tactic.Grind
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Races

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Access AccessKind InRange Location LockState Order)
open Iris.ProgramLogic

theorem next_access_head_not_value {e : Expr} {heap : Heap} {a : Access} {l : Location}
    (access : NextAccessHead e heap a l) : e.toValue = none := by
  cases access <;> rfl

private theorem subredexes_are_values {e : Expr} {heap : Heap} {a : Access} {l : Location}
    (access : NextAccessHead e heap a l) : EctxLanguage.SubredexesAreValues (Ectx := Context) e := by
  apply EctxItemLanguage.subredexes_are_values
  intro frame hole eq
  change e = frame.fill hole at eq
  change hole.toValue.isSome
  cases access <;> cases frame <;> simp_all [ContextItem.fill] <;> grind [Expr.toValue]

theorem next_access_head_reducible_ctx {e : Expr} {heap accessHeap : Heap} {a : Access}
    {l : Location} {context : Context} (access : NextAccessHead e accessHeap a l)
    (red : PrimStep.Reducible (context.fill e, heap)) : HeadReducible e heap := by
  have inner := Language.Context.reducible_fill_inv (EvContext.fill context)
    (next_access_head_not_value access) red
  obtain ⟨_, result, next, children, step⟩ :=
    EctxLanguage.baseStep_reducible_of_primStep_reducible inner (subredexes_are_values access)
  exact ⟨result, next, children, step.2⟩

theorem next_access_head_reducible_state {e : Expr} {heap : Heap} {a : Access} {l : Location}
    (access : NextAccessHead e heap a l) (red : HeadReducible e heap)
    (avoids : HeadReducesWithoutFault e heap) :
    ∃ cell, heap l = some cell ∧ AccessAllowsLock a cell.lock := by
  obtain ⟨_, _, _, step⟩ := red
  cases access with
  | read =>
    cases step <;> try cases ‹ControlStep _ _›
    all_goals exact ⟨_, by assumption, by simp [AccessAllowsLock]⟩
  | write =>
    cases step <;> try cases ‹ControlStep _ _›
    all_goals exact ⟨_, by assumption, by simp [AccessAllowsLock]⟩
  | casFail =>
    cases step <;> try cases ‹ControlStep _ _›
    all_goals exact ⟨_, by assumption, by simp [AccessAllowsLock]⟩
  | casSuc expected replacement lookup equal =>
    rename_i _ lock _ _ _ _ _
    cases lock with
    | wst => cases step <;> first | cases ‹ControlStep _ _› | simp_all
    | rst n =>
      have zero : n = 0 := by
        by_cases hn : n = 0
        · exact hn
        · exact False.elim (avoids _ _ _
            (.casStuck expected replacement lookup (Nat.pos_of_ne_zero hn) equal) rfl)
      exact ⟨_, lookup, zero⟩
  | free lo hi =>
    cases step with
    | control control => cases control
    | free _ valid =>
      have present := (valid _).mpr ⟨lo, hi⟩
      cases h : heap _ <;> simp_all [AccessAllowsLock]

theorem next_access_head_na1_step {e result : Expr} {heap next : Heap} {children : List Expr}
    {kind : AccessKind} {l : Location}
    (access : NextAccessHead e heap (kind, .na1) l)
    (step : HeadStep e heap result next children) :
    NextAccessHead result next (kind, .na2) l := by
  cases access with
  | read =>
    cases step with
    | control control => cases control
    | readNa1 => exact .read
  | write value =>
    cases step with
    | control control => cases control
    | writeNa1 => exact .write value

private theorem lookup_set_same (heap : Heap) (l : Location) (cell : Cell) :
    heap.set l cell l = some cell := by simp [Heap.set]

private theorem literalView_set_missing {heap : Heap} {l p : Location} {cell : Cell}
    (present : (heap l).isSome) (missing : heap.literalView p = none) :
    (heap.set l cell).literalView p = none := by
  have hp : heap p = none := by simpa [Heap.literalView] using missing
  have different : p ≠ l := by
    rintro rfl
    simp [hp] at present
  simpa [Heap.literalView, Heap.set, different] using missing

/-- A lock-only update preserves the payload and occupancy, including the
dangling-pointer equality outcomes used to classify CAS. -/
private theorem next_access_after_lock {e : Expr} {heap : Heap} {a : Access}
    {l : Location} {lock lock' : LockState} {v : Value}
    (lookup : heap l = some ⟨lock, v⟩) (access : NextAccessHead e heap a l) :
    NextAccessHead e (heap.set l ⟨lock', v⟩) a l := by
  have present : (heap l).isSome := by simp [lookup]
  cases access with
  | read => exact .read
  | write value => exact .write value
  | free lo hi => exact .free lo hi
  | casFail expected replacement other ne =>
    rw [lookup] at other
    cases other
    exact .casFail expected replacement (lookup_set_same ..) ne
  | casSuc expected replacement other eq =>
    rw [lookup] at other
    cases other
    refine .casSuc expected replacement (lookup_set_same ..) ?_
    cases eq with
    | intRefl => exact .intRefl _
    | locRefl => exact .locRefl _
    | locUnallocL missing => exact .locUnallocL (literalView_set_missing present missing)
    | locUnallocR missing => exact .locUnallocR (literalView_set_missing present missing)

theorem next_access_head_na1_concurrent_step {e result other : Expr} {heap next : Heap}
    {children : List Expr} {kind : AccessKind}
    {a : Access} {l : Location} (access : NextAccessHead e heap (kind, .na1) l)
    (step : HeadStep e heap result next children) (rival : NextAccessHead other heap a l) :
    NextAccessHead other next a l := by
  cases access with
  | read =>
    cases step with
    | control control => cases control
    | readNa1 lookup => exact next_access_after_lock lookup rival
  | write =>
    cases step with
    | control control => cases control
    | writeNa1 _ lookup => exact next_access_after_lock lookup rival

private theorem step_needs_cell {e : Expr} {heap next : Heap} {a : Access} {l : Location}
    (access : NextAccessHead e heap a l) (red : HeadReducible e next) : (next l).isSome := by
  obtain ⟨_, _, _, step⟩ := red
  cases access with
  | read | write | casFail | casSuc =>
    cases step <;> first | cases ‹ControlStep _ _› | simp [*]
  | free lo hi =>
    cases step with
    | control control => cases control
    | free _ valid => exact (valid _).mpr ⟨lo, hi⟩

theorem next_access_head_free_concurrent_step {e result other : Expr} {heap next : Heap}
    {children : List Expr} {order : Order}
    {a : Access} {l : Location} (access : NextAccessHead e heap (.free, order) l)
    (step : HeadStep e heap result next children) (rival : NextAccessHead other heap a l) :
    ¬ HeadReducible other next := by
  intro red
  have present := step_needs_cell rival red
  cases access with
  | free lo hi =>
    rename_i size base i
    cases step with
    | control control => cases control
    | free =>
      have offset : base.offset + i - base.offset = i := by omega
      simp [Heap.freeMem, InRange, Location.shift, offset, lo, hi] at present

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Races
