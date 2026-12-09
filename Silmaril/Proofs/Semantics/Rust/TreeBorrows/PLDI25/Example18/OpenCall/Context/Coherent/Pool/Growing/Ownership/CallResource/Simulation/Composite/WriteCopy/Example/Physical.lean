module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Physical

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Cleanup (callEntry writerPayload writerView)
open Iris Iris.BI Iris.Std.PartialMap

attribute [local instance] lexOrd

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain (address writerTag rootTag protector written protectedState protectedTags payload publicArg)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example

open Callee (prim_iff)
open CallResource.Simulation.Cleanup.EmptyMain (written_copy close_leaf close_canonical)

private theorem single_iff {program : OpenCall.Program} {code : Source.Expr} {state : Sparse.State}
    {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step program) (singleton code state) i next ↔
      i = 0 ∧ ∃ out after, Activation.Step program state code out after ∧ next = ⟨[out], after⟩ := by
  constructor
  · intro step
    cases step with
    | run atCode leaf =>
      have inside := (List.getElem?_eq_some_iff.mp atCode).1
      have eq : i = 0 := Nat.lt_one_iff.mp inside
      subst i
      cases Sum.inl.inj (Option.some.inj atCode)
      exact ⟨rfl, _, _, leaf, rfl⟩
  · rintro ⟨rfl, out, after, leaf, rfl⟩
    exact .run rfl leaf

private theorem known_state {program : OpenCall.Program} {code : Source.Expr} {state after : Sparse.State}
    {i : Nat} {next : Example18.Pool} {out : Example18.Thread}
    (law : ∀ r s, Activation.Step program state code r s ↔ r = out ∧ s = after) :
    Concurrent.PoolStep (Activation.Step program) (singleton code state) i next ↔
      i = 0 ∧ next = ⟨[out], after⟩ := by
  rw [single_iff]
  constructor
  · rintro ⟨rfl, _, _, leaf, rfl⟩
    obtain ⟨rfl, rfl⟩ := (law _ _).mp leaf
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, _, _, (law _ _).mpr ⟨rfl, rfl⟩, rfl⟩

theorem dispatch_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step (Program.denote table)) start i next ↔
      i = 0 ∧ next = atStore := by
  apply known_state
  intro out after
  have applied : function.apply (.val []) = writeCode := by
    simp [OpenCall.Function.apply, function, writeCode, OpenCall.seq, copyCode, copyLet, closeCode, Expr.subst]
  constructor
  · intro step
    obtain ⟨_, head, rfl⟩ := prim_iff.mp step
    obtain ⟨fn, lookup, rfl, rfl⟩ := Callee.call_inv head
    have found : Program.denote table "f" = some function := rfl
    cases Option.some.inj (lookup.symm.trans found)
    exact ⟨by rw [applied]; rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact prim_iff.mpr ⟨function.apply (.val []), ⟨[], _, _, rfl, rfl,
      Or.inl (.pure (.callPS rfl))⟩, by rw [applied]; rfl⟩

theorem pointer_dispatch_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step (Program.denote table)) pointerStart i next ↔
      i = 0 ∧ next = atStore := by
  apply known_state
  intro out after
  have applied : function.apply publicArg = writeCode := by
    simp [OpenCall.Function.apply, function, writeCode, OpenCall.seq, copyCode, copyLet, closeCode, Expr.subst]
  constructor
  · intro step
    obtain ⟨_, head, rfl⟩ := prim_iff.mp step
    obtain ⟨fn, lookup, rfl, rfl⟩ := Callee.call_inv head
    have found : Program.denote table "f" = some function := rfl
    cases Option.some.inj (lookup.symm.trans found)
    exact ⟨by rw [applied]; rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact prim_iff.mpr ⟨function.apply publicArg, ⟨[], _, _, rfl, rfl,
      Or.inl (.pure (.callPS rfl))⟩, by rw [applied]; rfl⟩

theorem store_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step (Program.denote table)) atStore i next ↔
      i = 0 ∧ next = discard := by
  apply known_state
  intro out after
  have leaf : Activation.Step (Program.denote table) protectedState writeCode
      (.inl (OpenCall.seq (.val [.poison]) copyCode)) (written 0) :=
    Activation.literal_store_step_iff.mpr ⟨rfl, rfl, _, _, rfl, Guarded.EmptyMain.write_run, rfl⟩
  exact ⟨fun actual => Activation.literal_store_deterministic actual leaf,
    fun ⟨outEq, stateEq⟩ => outEq.symm ▸ stateEq.symm ▸ leaf⟩

theorem discard_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step (Program.denote table)) discard i next ↔
      i = 0 ∧ next = atCopy := by
  apply known_state
  intro out after
  exact Callee.result_let_step_iff (r := .val [.poison])

theorem copy_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step (Program.denote table)) atCopy i next ↔
      i = 0 ∧ next = bound := by
  have selected := Copy.Selected.selected_copy_iff (program := Program.denote table) (pool := hole)
    (frames := [copyLet]) (i := 0) (place := place) (next := next) rfl
  have bounds := Callee.bounds (Program.denote table)
  constructor
  · intro step
    have same : i = 0 := by
      cases step with
      | run lookup _ => exact Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp lookup).1
    subst i
    obtain ⟨v, state, head, rfl⟩ := selected.mp step
    obtain ⟨bytes, read, result, _⟩ := (Source.prim_step_copy_iff bounds _ _ _ _ _).mp head
    cases Option.some.inj (read.symm.trans (written_copy 0))
    cases Expr.val.inj result
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact selected.mpr ⟨_, _, (Source.prim_step_copy_iff bounds _ _ _ _ _).mpr
      ⟨_, written_copy 0, rfl, rfl⟩, rfl⟩

theorem bind_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step (Program.denote table)) bound i next ↔
      i = 0 ∧ next = atClose := by
  apply known_state
  intro out after
  have iff := Callee.result_let_step_iff (program := Program.denote table)
    (s := written 0) (s' := after) (binder := copyLet.binder) (rest := copyLet.tail)
    (r := .val [.integer 0]) (next := out)
  change Activation.Step (Program.denote table) (written 0)
    (.letE copyLet.binder (.val [.integer 0]) copyLet.tail) out after ↔
    out = .inl (closeCode (.val [.integer 0])) ∧ after = written 0
  simpa [copyLet, closeCode, OpenCall.seq, Expr.bindResult, Expr.subst, Result.toExpr, asThread, Expr.toResult] using iff

theorem close_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step (Program.denote table)) atClose i next ↔
      i = 0 ∧ next = closeResult := by
  apply known_state
  intro out after
  constructor
  · intro step
    obtain ⟨actual, rfl⟩ := Callee.literal_end_call_iff.mp step
    exact ⟨rfl, close_canonical actual⟩
  · rintro ⟨rfl, rfl⟩
    exact Callee.literal_end_call_iff.mpr ⟨close_leaf, rfl⟩

theorem return_iff {i : Nat} {next : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step (Program.denote table)) closeResult i next ↔
      i = 0 ∧ next = done := by
  apply known_state
  intro out after
  exact Callee.result_let_step_iff (r := .val [.poison])

private theorem safe_before {a b : Example18.Pool}
    (singleton : a.threads.length = 1)
    (legal : ∀ {i next}, Concurrent.PoolStep (Activation.Step (Program.denote table)) a i next ↔
      i = 0 ∧ next = b) (safe : Concurrent.PoolSafe (Activation.Step (Program.denote table)) b) :
    Concurrent.PoolSafe (Activation.Step (Program.denote table)) a := by
  intro _ last run i e picked
  cases run with
  | refl =>
    have same : i = 0 := Nat.lt_one_iff.mp (singleton ▸ (List.getElem?_eq_some_iff.mp picked).1)
    subst i
    have progress := legal.mpr ⟨rfl, rfl⟩
    cases progress with
    | run other leaf =>
      cases Sum.inl.inj (Option.some.inj (other.symm.trans picked))
      exact ⟨_, _, leaf⟩
  | cons first rest =>
    obtain ⟨_, rfl⟩ := legal.mp first
    exact safe rest picked

/-- Source safety quantifies over every schedule of the actual installed pool. -/
theorem source_safe :
    Concurrent.PoolSafe (Activation.Step (Program.denote table)) start := by
  apply safe_before rfl dispatch_iff
  apply safe_before rfl store_iff
  apply safe_before rfl discard_iff
  apply safe_before rfl copy_iff
  apply safe_before rfl bind_iff
  apply safe_before rfl close_iff
  apply safe_before rfl return_iff
  intro _ _ run i e picked
  cases run with
  | refl =>
    have same : i = 0 := Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp picked).1
    subst i
    cases picked
  | cons first _ =>
    cases first with
    | run lookup _ =>
      have same : _ = 0 := Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp lookup).1
      subst_vars
      cases lookup

theorem pointer_safe :
    Concurrent.PoolSafe (Activation.Step (Program.denote table)) pointerStart := by
  apply safe_before rfl pointer_dispatch_iff
  apply safe_before rfl store_iff
  apply safe_before rfl discard_iff
  apply safe_before rfl copy_iff
  apply safe_before rfl bind_iff
  apply safe_before rfl close_iff
  apply safe_before rfl return_iff
  intro _ _ run i e picked
  cases run with
  | refl =>
    have same : i = 0 := Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp picked).1
    subst i
    cases picked
  | cons first _ =>
    cases first with
    | run lookup _ =>
      have same : _ = 0 := Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp lookup).1
      subst_vars
      cases lookup

theorem scheduled_pointer_suffix_iff {schedule : List Nat} {last : Example18.Pool} :
    Concurrent.PoolSteps (Entry.Scheduled.Step (Program.denote table)) pointerStart schedule last ↔
      Concurrent.PoolSteps (Activation.Step (Program.denote table)) pointerStart schedule last := by
  constructor
  · intro run
    exact (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.restrict_run pointer_safe run).1
  · intro run
    exact Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.lift_run run

/-- A scheduled step from the caller-framed active slot lowers to the
underlying Activation step. The premise keeps the selected inner expression
running, so the caller-frame return bind is handled separately. -/
theorem framed_active_step {p q : Example18.Pool} {i : Nat} {inner : Source.Expr}
    (single : p.threads.length = 1)
    (found : p.threads[0]? = some (.inl inner))
    (canonical : Canonical p 0)
    (safe : Concurrent.PoolSafe (Activation.Step (Program.denote table)) p)
    (step : Concurrent.PoolStep (Entry.Scheduled.Step (Program.denote table))
      (fillPool [callerFrame] 0 p) i q) :
    ∃ r, Concurrent.PoolStep (Activation.Step (Program.denote table)) p 0 r ∧
      q = fillPool [callerFrame] 0 r := by
  cases step with
  | run lookup effect =>
    have index : i = 0 := by
      have len : (fillPool [callerFrame] 0 p).threads.length = 1 := by
        simpa [fillPool] using single
      exact Nat.lt_one_iff.mp (len ▸ (List.getElem?_eq_some_iff.mp lookup).1)
    subst i
    let code : Source.Expr := .letE callerFrame.binder inner callerFrame.tail
    have codeShape : fillThread [callerFrame] (.inl inner) = .inl code := by rfl
    rw [lookup_here, found] at lookup
    simp only [Option.map_some] at lookup
    rw [codeShape] at lookup
    have eqCode := Sum.inl.inj (Option.some.inj lookup)
    subst_vars
    obtain ⟨next, state, innerStep⟩ :
        ∃ next state, Activation.Step (Program.denote table) p.state inner next state :=
      safe .refl found
    obtain ⟨frameCode, frameShape, frameEffect⟩ :=
      Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_leaf [callerFrame] innerStep
    have sameCode : frameCode = code := by
      apply Sum.inl.inj
      exact frameShape.symm.trans codeShape
    subst frameCode
    have ready : Concurrent.Reducible (Activation.Step (Program.denote table))
        (fillPool [callerFrame] 0 p).state code :=
      ⟨_, _, frameEffect⟩
    have active : Activation.Step (Program.denote table)
        (fillPool [callerFrame] 0 p).state code _ _ :=
      (Entry.Scheduled.activation_step_iff ready).mp effect
    obtain ⟨r, inverse, shape⟩ :=
      Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.invert_selected found (canonical inner found)
        (.run (by rw [lookup_here, found]; simp [codeShape]) active)
    exact ⟨r, inverse, shape⟩

/-- Dispatch, activate, discard the store's administrative poison, physically
copy through the writer, bind the observed scalar, and close before returning. -/
theorem physical_run :
    Concurrent.PoolSteps (Activation.Step (Program.denote table)) start [0, 0, 0, 0, 0, 0, 0] done := by
  exact .cons (dispatch_iff.mpr ⟨rfl, rfl⟩) (.cons (store_iff.mpr ⟨rfl, rfl⟩)
    (.cons (discard_iff.mpr ⟨rfl, rfl⟩) (.cons (copy_iff.mpr ⟨rfl, rfl⟩)
      (.cons (bind_iff.mpr ⟨rfl, rfl⟩) (.cons (close_iff.mpr ⟨rfl, rfl⟩)
        (.cons (return_iff.mpr ⟨rfl, rfl⟩) .refl))))))

/-- The installed suffix is unchanged when the caller supplies the actual
public pointer returned by the entry prologue. -/
theorem pointer_physical_run :
    Concurrent.PoolSteps (Activation.Step (Program.denote table)) pointerStart
      [0, 0, 0, 0, 0, 0, 0] done := by
  exact .cons (pointer_dispatch_iff.mpr ⟨rfl, rfl⟩) (.cons (store_iff.mpr ⟨rfl, rfl⟩)
    (.cons (discard_iff.mpr ⟨rfl, rfl⟩) (.cons (copy_iff.mpr ⟨rfl, rfl⟩)
      (.cons (bind_iff.mpr ⟨rfl, rfl⟩) (.cons (close_iff.mpr ⟨rfl, rfl⟩)
        (.cons (return_iff.mpr ⟨rfl, rfl⟩) .refl))))))

theorem empty_ready_framed :
    Guarded.EmptyMain.ready = fillPool [callerFrame] 0 pointerStart := by
  rfl

/-- The first actual scheduled step from EmptyMain's ready pool lowers through
the caller frame at the initialized pointer handoff. -/
theorem ready_framed_active_step {q : Example18.Pool} {i : Nat}
    (step : Concurrent.PoolStep (Entry.Scheduled.Step (Program.denote table))
      Guarded.EmptyMain.ready i q) :
    ∃ r, Concurrent.PoolStep (Activation.Step (Program.denote table)) pointerStart 0 r ∧
      q = fillPool [callerFrame] 0 r := by
  have canonical : Canonical pointerStart 0 := by
    intro e found
    change some (Sum.inl (OpenCall.callExpr "f" publicArg)) = some (Sum.inl e) at found
    injection found with same
    cases same
    rfl
  apply framed_active_step rfl rfl canonical pointer_safe
  simpa only [empty_ready_framed] using step

/-- Binding the framed return uses the actual caller binder and tail, without
changing the state. This is the Activation edge paired by the guarded proof. -/
theorem activation_final_bind_iff {i : Nat} {q : Example18.Pool} :
    Concurrent.PoolStep (Activation.Step (Program.denote table))
      (fillPool [callerFrame] 0 done) i q ↔ i = 0 ∧ q = done := by
  have bind : Concurrent.PoolStep (Activation.Step (Program.denote table))
      (fillPool [callerFrame] 0 done) 0 q ↔ q = done := by
    simpa [callerFrame, Expr.bindResult, Expr.subst, Result.toExpr, asThread, Expr.toResult,
      fillPool, fillThread, Concurrent.Pool.replace, done] using
      (Guarded.External.Frame.selected_return_iff (program := Program.denote table) callerFrame []
        (p := done) (next := q) (i := 0) (r := .val [.integer 0]) rfl)
  constructor
  · intro step
    have index : i = 0 := by
      cases step with
      | run found _ => exact Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp found).1
    subst i
    exact ⟨rfl, bind.mp step⟩
  · rintro ⟨rfl, h⟩
    exact bind.mpr h

theorem framed_pointer_physical_run :
    Concurrent.PoolSteps (Activation.Step (Program.denote table))
      (fillPool [callerFrame] 0 pointerStart) [0, 0, 0, 0, 0, 0, 0]
      (fillPool [callerFrame] 0 done) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_steps (frames := [callerFrame]) (i := 0) pointer_physical_run

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
