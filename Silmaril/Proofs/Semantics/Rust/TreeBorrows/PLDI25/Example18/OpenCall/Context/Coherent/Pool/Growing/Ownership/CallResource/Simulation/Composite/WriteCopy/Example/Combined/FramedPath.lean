module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined.Transfer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined

abbrev OldProgram := Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.denote
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.table

private theorem atStore_safe : Concurrent.PoolSafe (Activation.Step OldProgram) atStore := by
  intro schedule last run i e found
  have first : Concurrent.PoolStep (Activation.Step OldProgram) pointerStart 0 atStore :=
    pointer_dispatch_iff.mpr ⟨rfl, rfl⟩
  exact pointer_safe (.cons first run) found

private theorem atStore_canonical : Canonical atStore 0 := by
  intro e found
  change some (Sum.inl writeCode) = some (Sum.inl e) at found
  cases Option.some.inj found
  rfl

theorem old_framed_atStore_step_iff {q : Example18.Pool} {i : Nat} :
    Concurrent.PoolStep (Entry.Scheduled.Step OldProgram)
      (fillPool [callerFrame] 0 atStore) i q ↔
      i = 0 ∧ q = fillPool [callerFrame] 0 discard := by
  constructor
  · intro step
    have ibound : i < (fillPool [callerFrame] 0 atStore).threads.length := by
      cases step with
      | run lookup _ => exact (List.getElem?_eq_some_iff.mp lookup).1
    have i0 : i = 0 := by
      have : i < 1 := by simpa [fillPool, atStore,
        Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.singleton] using ibound
      exact Nat.lt_one_iff.mp this
    obtain ⟨r, inner, shape⟩ := framed_active_step rfl rfl atStore_canonical atStore_safe step
    obtain ⟨hidx, hnext⟩ := store_iff.mp inner
    exact ⟨i0, hnext ▸ shape⟩
  · rintro ⟨rfl, rfl⟩
    have inner : Concurrent.PoolStep (Activation.Step OldProgram) atStore 0 discard :=
      store_iff.mpr ⟨rfl, rfl⟩
    have lifted := Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_step
      (frames := [callerFrame]) (i := 0) inner
    cases lifted with
    | run found leaf =>
      exact .run found
        (_root_.Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.of_activation leaf)

open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.EmptyMain
  (publicArg protectedState written)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example (singleton)
open Source

abbrev filled := fillPool [callerFrame] 0
abbrev OldStep := Activation.Step OldProgram
abbrev InstalledStep := Entry.Scheduled.Step Combined.program

private theorem selected_single {a b : Thread} {i : Nat} (h : [a][i]? = some b) :
    i = 0 ∧ a = b := by
  cases i with
  | zero => exact ⟨rfl, Option.some.inj h⟩
  | succ i => simp at h

/-- The two runtimes agree on the exact selection and endpoint at this phase. -/
private structure Edge (a b : Example18.Pool) : Prop where
  old : ∀ {i q}, Concurrent.PoolStep OldStep a i q ↔ i = 0 ∧ q = b
  transfer : ∀ {i q}, Concurrent.PoolStep InstalledStep a i q ↔ Concurrent.PoolStep OldStep a i q
  running : ∃ e, a.threads[0]? = some (.inl e)
  selected : ∀ {i e}, a.threads[i]? = some (.inl e) → i = 0

private theorem certify {a b : Example18.Pool} {code : Source.Expr} {state : Sparse.State}
    (shape : a = singleton code state)
    (noMain : NoMain code)
    (old : ∀ {i q}, Concurrent.PoolStep OldStep a i q ↔ i = 0 ∧ q = b) : Edge a b := by
  subst a
  have transfer {i : Nat} {q : Example18.Pool} :
      Concurrent.PoolStep (Activation.Step Combined.program) (singleton code state) i q ↔
        Concurrent.PoolStep OldStep (singleton code state) i q := by
    apply suffix_pool_step_iff
    intro e found
    obtain ⟨_, same⟩ := selected_single found
    exact Sum.inl.inj same ▸ noMain
  have forward := transfer.mpr (old.mpr ⟨rfl, rfl⟩)
  have ready : Concurrent.Reducible (Activation.Step Combined.program) state code := by
    cases forward with
    | run found leaf =>
      cases Sum.inl.inj (selected_single found).2
      exact ⟨_, _, leaf⟩
  refine ⟨old, ?_, ⟨code, rfl⟩, fun found => (selected_single found).1⟩
  intro i q
  constructor
  · intro step
    have index : i = 0 := by
      cases step with
      | run found _ => exact (selected_single found).1
    subst i
    exact transfer.mp ((scheduled_suffix_step_iff ready).mp step)
  · intro step
    cases transfer.mpr step with
    | run found leaf =>
      exact .run found
        (_root_.Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.of_activation leaf)

private theorem active_edge {a b : Example18.Pool} {code : Source.Expr} {state : Sparse.State}
    (shape : a = singleton code state) (running : code.toResult = none)
    (noMain : NoMain code)
    (inner : ∀ {i q}, Concurrent.PoolStep OldStep a i q ↔ i = 0 ∧ q = b) :
    Edge (filled a) (filled b) := by
  subst a
  apply certify (code := .letE callerFrame.binder code callerFrame.tail) (state := state) rfl
  · simpa [NoMain, callerFrame] using noMain
  · intro i q
    constructor
    · intro step
      have index : i = 0 := by
        cases step with
        | run found _ => exact (selected_single found).1
      subst i
      change Concurrent.PoolStep OldStep (filled (singleton code state)) 0 q at step
      obtain ⟨r, step, shape⟩ := Guarded.External.Frame.invert_selected
        (frames := [callerFrame]) (p := singleton code state) (e := code) rfl running step
      exact ⟨rfl, shape.trans (congrArg filled (inner.mp step).2)⟩
    · rintro ⟨rfl, rfl⟩
      exact Guarded.External.Frame.fill_step (frames := [callerFrame]) (i := 0)
        (inner.mpr ⟨rfl, rfl⟩)

private theorem result_noMain (arg : Source.Result) : NoMain arg.toExpr := by
  cases arg <;> simp [Result.toExpr, NoMain]

private theorem dispatch_edge : Edge (filled pointerStart) (filled atStore) := by
  apply active_edge (code := OpenCall.callExpr "f" publicArg) (state := protectedState)
    rfl rfl ?_ pointer_dispatch_iff
  simp only [OpenCall.callExpr, NoMain, true_and]
  refine ⟨result_noMain publicArg, ?_⟩
  intro h
  injection h with values
  have names := Sparse.Scalar.function.inj (List.cons.inj values).1
  contradiction

private theorem store_edge : Edge (filled atStore) (filled discard) := by
  exact active_edge (code := writeCode) (state := protectedState) rfl rfl (by
    simp [NoMain, writeCode, copyCode, copyLet, closeCode, OpenCall.seq]) store_iff

private theorem discard_edge : Edge (filled discard) (filled atCopy) := by
  exact active_edge (code := OpenCall.seq (.val [.poison]) copyCode) (state := written 0)
    rfl rfl (by simp [NoMain, copyCode, copyLet, closeCode, OpenCall.seq]) discard_iff

private theorem copy_edge : Edge (filled atCopy) (filled bound) := by
  -- `atCopy` is itself a frame fill of `hole`. Expose its actual singleton
  -- code before certifying the outer caller frame and inverting its lookup.
  exact active_edge (code := .letE copyLet.binder (.copy (.place place)) copyLet.tail)
    (state := written 0) rfl rfl (by simp [NoMain, copyLet, closeCode, OpenCall.seq]) copy_iff

private theorem bind_edge : Edge (filled bound) (filled atClose) := by
  exact active_edge (code := .letE copyLet.binder (.val [.integer 0]) copyLet.tail)
    (state := written 0) rfl rfl (by simp [NoMain, copyLet, closeCode, OpenCall.seq]) bind_iff

private theorem close_edge : Edge (filled atClose) (filled closeResult) := by
  exact active_edge (code := closeCode (.val [.integer 0])) (state := written 0)
    rfl rfl (by simp [NoMain, closeCode, OpenCall.seq]) close_iff

private theorem return_edge : Edge (filled closeResult) (filled done) := by
  exact active_edge (code := OpenCall.seq (.val [.poison]) (.val [.integer 0]))
    (state := done.state) rfl rfl (by simp [NoMain, OpenCall.seq]) return_iff

private theorem caller_bind : Edge (filled done) done := by
  apply certify (code := .letE callerFrame.binder (.val [.integer 0]) callerFrame.tail)
    (state := done.state) rfl (by simp [NoMain, callerFrame]) activation_final_bind_iff

private inductive Path : Example18.Pool → Prop where
  | boundary : Path (filled done)
  | advance {a b} : Edge a b → Path b → Path a

private theorem path : Path (filled pointerStart) :=
  .advance dispatch_edge (.advance store_edge (.advance discard_edge (.advance copy_edge
    (.advance bind_edge (.advance close_edge (.advance return_edge .boundary))))))

/-- Restrict the actual returning target schedule to its guarded prefix and
final bind. Induction consumes selections from the given physical run. -/
private theorem Path.split_return {a last : Example18.Pool} {schedule : List Nat} {value : Source.Result}
    (p : Path a) (run : Concurrent.PoolSteps InstalledStep a schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    Concurrent.PoolSteps OldStep a schedule last ∧ last = done := by
  have finish {is : List Nat} (tail : Concurrent.PoolSteps InstalledStep done is last) :
      is = [] ∧ last = done := by
    cases tail with
    | refl => exact ⟨rfl, rfl⟩
    | cons first _ =>
      cases first with
      | run found _ => cases (selected_single found).2
  induction p generalizing schedule with
  | boundary =>
    cases run with
    | refl => cases returned
    | cons first tail =>
      have first' := caller_bind.transfer.mp first
      obtain ⟨rfl, rfl⟩ := caller_bind.old.mp first'
      obtain ⟨rfl, rfl⟩ := finish tail
      exact ⟨.cons first' .refl, rfl⟩
  | advance edge _ ih =>
    cases run with
    | refl =>
      obtain ⟨e, found⟩ := edge.running
      cases (found.symm.trans returned)
    | cons first tail =>
      have step := edge.transfer.mp first
      obtain ⟨rfl, rfl⟩ := edge.old.mp step
      obtain ⟨guarded, lastEq⟩ := ih tail
      exact ⟨.cons step guarded, lastEq⟩

/-- Lift the given old Activation witness, without replacing its schedule
or endpoint by a separately constructed run. -/
private theorem Path.lift {a last : Example18.Pool} {schedule : List Nat}
    (p : Path a) (run : Concurrent.PoolSteps OldStep a schedule last) :
    Concurrent.PoolSteps InstalledStep a schedule last := by
  induction p generalizing schedule with
  | boundary =>
    cases run with
    | refl => exact .refl
    | cons first tail =>
      have next := caller_bind.transfer.mpr first
      obtain ⟨rfl, rfl⟩ := caller_bind.old.mp first
      cases tail with
      | refl => exact .cons next .refl
      | cons step _ =>
        cases step with
        | run found _ => cases (selected_single found).2
  | advance edge _ ih =>
    cases run with
    | refl => exact .refl
    | cons first tail =>
      obtain ⟨_, rfl⟩ := edge.old.mp first
      exact .cons (edge.transfer.mpr first) (ih tail)

private theorem Edge.safe_before {a b : Example18.Pool} (edge : Edge a b)
    (safe : Concurrent.PoolSafe OldStep b) : Concurrent.PoolSafe OldStep a := by
  intro _ _ run i e found
  cases run with
  | refl =>
    -- At each certified phase the single running slot has a step. Recover
    -- its index from the singleton shape carried by the certificate.
    have index : i = 0 := edge.selected found
    subst i
    have step := edge.old.mpr ⟨rfl, rfl⟩
    cases step with
    | run lookup leaf =>
      cases Sum.inl.inj (Option.some.inj (lookup.symm.trans found))
      exact ⟨_, _, leaf⟩
  | cons first tail =>
    obtain ⟨_, rfl⟩ := edge.old.mp first
    exact safe tail found

/-- The framed source input is safe throughout the reached suffix, including
its pending caller bind. -/
theorem framed_ready_safe : Concurrent.PoolSafe OldStep Combined.ready := by
  change Concurrent.PoolSafe OldStep (filled pointerStart)
  have terminal : Concurrent.PoolSafe OldStep done := by
    intro _ _ run i e found
    cases run with
    | refl => cases (selected_single found).2
    | cons first _ =>
      cases first with
      | run lookup _ => cases (selected_single lookup).2
  have allSafe {a} (p : Path a) : Concurrent.PoolSafe OldStep a := by
    induction p with
    | boundary => exact caller_bind.safe_before terminal
    | advance edge _ ih => exact edge.safe_before ih
  intro _ _ run i e found
  exact allSafe path run found

theorem restrict_returning_suffix {schedule : List Nat} {last : Example18.Pool}
    {value : Source.Result}
    (run : Concurrent.PoolSteps InstalledStep Combined.ready schedule last)
    (returned : last.threads[0]? = some (.inr value)) :
    Concurrent.PoolSteps OldStep Combined.ready schedule last ∧ last = done :=
  path.split_return run returned

theorem lift_suffix {schedule : List Nat} {last : Example18.Pool}
    (run : Concurrent.PoolSteps OldStep Combined.ready schedule last) :
    Concurrent.PoolSteps InstalledStep Combined.ready schedule last :=
  path.lift run

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.WriteCopy.Example.Combined
