module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Physical

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program
open OpenCall (PureHead)
open Source

abbrev OldTable :=
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.table

abbrev OldProgram :=
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.denote OldTable

theorem lookup_agreement {name : String} (notMain : name ≠ "main") :
    Combined.program name = OldProgram name := by
  change ((((∅ : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Table).insert "main" _).insert "f" _)[name]?) =
    (((∅ : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Table).insert "f" _)[name]?)
  rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert]
  rw [Std.ExtTreeMap.getElem?_insert]
  have notMain' : ¬ "main" = name := fun h => notMain h.symm
  simp [notMain']

private theorem call_name_not_main {name : String} {arg : Source.Result}
    (noMain : NoMain (OpenCall.callExpr name arg)) : name ≠ "main" := by
  simp only [NoMain, OpenCall.callExpr] at noMain
  intro same
  apply noMain.2.2
  simp [same]

private theorem noMain_redex {frames : List Source.Frame} {redex : Source.Expr}
    (noMain : NoMain (Source.fill frames redex)) : NoMain redex := by
  have frame_noMain {frame : Source.Frame} {e : Source.Expr}
      (h : NoMain (frame.fill e)) : NoMain e := by
    cases frame <;> simp only [Source.Frame.fill, NoMain] at h ⊢ <;>
      first | exact h | exact h.1 | exact h.2 | exact h.2.1
  induction frames generalizing redex with
  | nil => simpa [Source.fill] using noMain
  | cons frame frames ih =>
    exact frame_noMain (ih (by simpa [Source.fill] using noMain))

private theorem pure_head_transfer {e e' : Source.Expr} (noMain : NoMain e) :
    PureHead Combined.program e e' →
    PureHead OldProgram e e' := by
  intro head
  cases head with
  | callPS lookup =>
    have nameNotMain := call_name_not_main noMain
    exact .callPS ((lookup_agreement nameNotMain).symm ▸ lookup)
  | letPS proof => exact .letPS proof
  | refPS p => exact .refPS p
  | casePS nonnegative found => exact .casePS nonnegative found

private theorem head_transfer {e e' : Source.Expr} {s s' : Sparse.State} {spawned : List Source.Expr}
    (noMain : NoMain e) :
    OpenCall.Head Combined.program e s e' s' spawned →
      OpenCall.Head OldProgram e s e' s' spawned := by
  intro head
  cases head with
  | pure h => exact .pure (pure_head_transfer noMain h)
  | write size lookup block update => exact .write size lookup block update

private theorem head_transfer_rev {e e' : Source.Expr} {s s' : Sparse.State} {spawned : List Source.Expr}
    (noMain : NoMain e) :
    OpenCall.Head OldProgram e s e' s' spawned →
      OpenCall.Head Combined.program e s e' s' spawned := by
  intro head
  cases head with
  | pure h =>
    cases h with
    | callPS lookup =>
      exact .pure (.callPS ((lookup_agreement (call_name_not_main noMain)).symm ▸ lookup))
    | letPS proof => exact .pure (.letPS proof)
    | refPS p => exact .pure (.refPS p)
    | casePS nonnegative found => exact .pure (.casePS nonnegative found)
  | write size lookup block update => exact .write size lookup block update

private theorem leaf_transfer {s : Sparse.State} {e : Source.Expr} {next : Thread} {s' : Sparse.State}
    (noMain : NoMain e) :
    OpenCall.leaf Combined.program s e next s' → OpenCall.leaf OldProgram s e next s' := by
  rintro ⟨out, prim, rfl⟩
  obtain ⟨frames, redex, reduct, shape, result, head⟩ := prim
  exact ⟨out, ⟨frames, redex, reduct, shape, result,
    head_transfer (noMain_redex (shape ▸ noMain)) head⟩, rfl⟩

theorem activation_step_transfer {s : Sparse.State} {e : Source.Expr} {next : Thread} {s' : Sparse.State}
    (noMain : NoMain e) :
    Activation.Step Combined.program s e next s' →
      Activation.Step OldProgram s e next s' := by
  intro step
  cases step with
  | inl leaf => exact .inl (leaf_transfer noMain leaf)
  | inr suffix => exact .inr suffix

theorem activation_step_transfer_rev {s : Sparse.State} {e : Source.Expr} {next : Thread} {s' : Sparse.State}
    (noMain : NoMain e) :
    Activation.Step OldProgram s e next s' →
      Activation.Step Combined.program s e next s' := by
  intro step
  cases step with
  | inl leaf =>
    obtain ⟨out, prim, rfl⟩ := leaf
    obtain ⟨frames, redex, reduct, shape, result, head⟩ := prim
    exact .inl ⟨out, ⟨frames, redex, reduct, shape, result,
      head_transfer_rev (noMain_redex (shape ▸ noMain)) head⟩, rfl⟩
  | inr suffix => exact .inr suffix

/- Concrete closure for the first post-dispatch phase.  The singleton index
  and expression are recovered from the actual pool lookup. -/
theorem atStore_noMain {i : Nat} {e : Source.Expr}
    (found : atStore.threads[i]? = some (.inl e)) : NoMain e := by
  have hiBound := (List.getElem?_eq_some_iff.mp found).1
  have hi : i = 0 := by
    simpa [atStore, Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.singleton] using hiBound
  subst i
  simp only [atStore, Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.singleton] at found
  cases Option.some.inj found
  simp [NoMain, writeCode, copyCode, copyLet, closeCode, OpenCall.seq]

/-- At any reached singleton, the scheduled runtime has no extra entry event
once local Activation reducibility has been checked. -/
theorem scheduled_singleton_step_iff {program : OpenCall.Program}
    {code : Source.Expr} {state : Sparse.State} {next : Example18.Pool}
    (ready : Concurrent.Reducible (Activation.Step program) state code) :
    Concurrent.PoolStep (Entry.Scheduled.Step program) (singleton code state) 0 next ↔
      Concurrent.PoolStep (Activation.Step program) (singleton code state) 0 next := by
  constructor
  · intro step
    cases step with
    | run found effect =>
      rename_i e next state
      have same : e = code := by simpa [Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.singleton] using found.symm
      subst e
      exact .run found ((Entry.Scheduled.activation_step_iff ready).mp effect)
  · intro step
    cases step with
    | run found effect =>
      rename_i e next state
      have same : e = code := by simpa [Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.singleton] using found.symm
      subst e
      exact .run found ((Entry.Scheduled.activation_step_iff ready).mpr effect)

/-- A selected pool slot transfers in both directions when its reached caller
    expression has no `main` dispatch.  The pool and state are unchanged by
    this adapter, leaving scheduler and source-replay obligations explicit. -/
theorem pool_step_transfer_iff {pool next : Example18.Pool} {i : Nat}
    (noMain : ∀ {e : Source.Expr}, pool.threads[i]? = some (.inl e) → NoMain e) :
    Concurrent.PoolStep (Activation.Step Combined.program) pool i next ↔
      Concurrent.PoolStep (Activation.Step OldProgram) pool i next := by
  constructor
  · intro step
    cases step with
    | run lookup effect =>
      exact .run lookup (activation_step_transfer (noMain lookup) effect)
  · intro step
    cases step with
    | run lookup effect =>
      exact .run lookup (activation_step_transfer_rev (noMain lookup) effect)

theorem pool_steps_transfer_iff {pool last : Example18.Pool} {schedule : List Nat}
    (noMain : ∀ {p : Example18.Pool} {i : Nat} {e : Source.Expr},
      p.threads[i]? = some (.inl e) → NoMain e) :
    Concurrent.PoolSteps (Activation.Step Combined.program) pool schedule last ↔
      Concurrent.PoolSteps (Activation.Step OldProgram) pool schedule last := by
  constructor <;> intro run
  · induction run with
    | refl => exact .refl
    | cons step tail ih => exact .cons ((pool_step_transfer_iff noMain).mp step) ih
  · induction run with
    | refl => exact .refl
    | cons step tail ih => exact .cons ((pool_step_transfer_iff noMain).mpr step) ih


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
