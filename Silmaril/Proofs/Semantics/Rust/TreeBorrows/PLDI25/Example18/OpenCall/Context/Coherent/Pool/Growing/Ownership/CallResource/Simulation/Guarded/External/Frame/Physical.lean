module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open OpenCall (Program)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded (Replay)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame

theorem fill_code (frames : List Let) (thread : Example18.Thread) :
    (fillThread frames thread).elim id Result.toExpr =
      Source.fill (frames.map fun f => .letRhs f.binder f.tail) (thread.elim id Result.toExpr) := by
  induction frames generalizing thread with
  | nil => rfl
  | cons f fs ih => exact ih (f.wrap thread)

theorem fill_append (inner outer : List Let) (i : Nat) (p : Example18.Pool) :
    fillPool (inner ++ outer) i p = fillPool outer i (fillPool inner i p) := by
  have compose (thread : Example18.Thread) :
      fillThread (inner ++ outer) thread = fillThread outer (fillThread inner thread) := by
    induction inner generalizing thread with
    | nil => rfl
    | cons f fs ih => exact ih (f.wrap thread)
  unfold fillPool
  congr 1
  rw [List.modify_modify_eq]
  exact congrArg (p.threads.modify i) (funext compose)

theorem lookup_here {frames : List Let} {p : Example18.Pool} {i : Nat} :
    (fillPool frames i p).threads[i]? = p.threads[i]?.map (fillThread frames) :=
  List.getElem?_modify_eq _ _ _

theorem lookup_other {frames : List Let} {p : Example18.Pool} {i j : Nat} (apart : i ≠ j) :
    (fillPool frames i p).threads[j]? = p.threads[j]? :=
  List.getElem?_modify_ne _ _ apart

theorem fill_replace {frames : List Let} {p : Example18.Pool} {i j : Nat}
    {th : Example18.Thread} {s : Sparse.State} :
    fillPool frames i (p.replace j th s) =
      (fillPool frames i p).replace j (if i = j then fillThread frames th else th) s := by
  unfold fillPool Concurrent.Pool.replace
  congr 1
  apply List.ext_getElem?
  intro k
  by_cases atI : i = k <;> by_cases atJ : j = k
  · subst k j
    simp [List.getElem?_set]
  · subst k
    simp [List.getElem?_set_ne atJ, List.getElem?_modify_eq]
  · subst k
    simp [List.getElem?_modify_ne _ _ atI, List.getElem?_set, atI]
  · simp [List.getElem?_modify_ne _ _ atI, List.getElem?_set_ne atJ]

private theorem asThread_code (e : Source.Expr) : (asThread e).elim id Result.toExpr = e := by
  cases e <;> rfl

private theorem canonical_output {e e' : Source.Expr} (found : asThread e = .inl e') :
    e'.toResult = none := by
  unfold asThread at found
  split at found
  · contradiction
  · cases found
    assumption

theorem canonical_replace {p : Example18.Pool} {i : Nat} {e : Source.Expr} {s : Sparse.State} :
    Canonical (p.replace i (asThread e) s) i := by
  intro code found
  by_cases bound : i < p.threads.length
  · change (p.threads.set i (asThread e))[i]? = _ at found
    rw [List.getElem?_set_self bound] at found
    exact canonical_output (Option.some.inj found)
  · simp [Concurrent.Pool.replace, bound] at found

theorem canonical_step {program : Program} {p q : Example18.Pool} {i j : Nat}
    (canonical : Canonical p i) (step : Concurrent.PoolStep (Activation.Step program) p j q) :
    Canonical q i := by
  cases step with
  | run atCode leaf =>
    by_cases same : i = j
    · subst j
      obtain ⟨out, _, rfl⟩ := Callee.prim_iff.mp leaf
      exact canonical_replace
    · intro code atCode
      exact canonical code (by simpa only [Concurrent.Pool.replace, List.getElem?_set_ne (Ne.symm same)] using atCode)

theorem canonical_steps {program : Program} {p q : Example18.Pool} {i : Nat} {schedule : List Nat}
    (canonical : Canonical p i) (run : Concurrent.PoolSteps (Activation.Step program) p schedule q) :
    Canonical q i := by
  induction run with
  | refl => exact canonical
  | cons step _ ih => exact ih (canonical_step canonical step)

theorem fill_leaf {program : Program} (frames : List Let) {s s' : Sparse.State}
    {e : Source.Expr} {th : Example18.Thread}
    (step : Activation.Step program s e th s') :
    ∃ code, fillThread frames (.inl e) = .inl code ∧
      Activation.Step program s code (fillThread frames th) s' := by
  induction frames generalizing e th with
  | nil => exact ⟨e, rfl, step⟩
  | cons f fs ih =>
    obtain ⟨out, _, rfl⟩ := Callee.prim_iff.mp step
    have lifted : Activation.Step program s (.letE f.binder e f.tail)
        (f.wrap (asThread out)) s' := by
      unfold Let.wrap
      rw [asThread_code]
      exact (Callee.let_rhs_step_iff (Callee.step_running step)).mpr ⟨out, step, rfl⟩
    exact ih lifted

theorem invert_leaf {program : Program} (frames : List Let) {s s' : Sparse.State}
    {e code : Source.Expr} {th : Example18.Thread} (running : e.toResult = none)
    (shape : fillThread frames (.inl e) = .inl code)
    (actual : Activation.Step program s code th s') :
    ∃ out, Activation.Step program s e out s' ∧ th = fillThread frames out := by
  induction frames generalizing e code th with
  | nil =>
    cases Sum.inl.inj shape
    exact ⟨th, actual, rfl⟩
  | cons f fs ih =>
    obtain ⟨_, inside, rfl⟩ := ih (e := .letE f.binder e f.tail) rfl shape actual
    obtain ⟨out, edge, rfl⟩ := (Callee.let_rhs_step_iff running).mp inside
    exact ⟨asThread out, edge, by simp only [fillThread, Let.wrap, asThread_code]; rfl⟩

theorem fill_step {program : Program} {frames : List Let} {p q : Example18.Pool} {i j : Nat}
    (step : Concurrent.PoolStep (Activation.Step program) p j q) :
    Concurrent.PoolStep (Activation.Step program) (fillPool frames i p) j (fillPool frames i q) := by
  cases step with
  | run atCode leaf =>
    rw [fill_replace]
    by_cases same : i = j
    · subst j
      obtain ⟨code, shape, lifted⟩ := fill_leaf frames leaf
      rw [ite_eq_left rfl]
      exact .run (by rw [lookup_here, atCode]; exact congrArg some shape) lifted
    · rw [ite_eq_right same]
      exact .run ((lookup_other same).trans atCode) leaf

theorem invert_selected {program : Program} {frames : List Let} {p next : Example18.Pool}
    {i : Nat} {e : Source.Expr} (atCode : p.threads[i]? = some (.inl e)) (running : e.toResult = none)
    (step : Concurrent.PoolStep (Activation.Step program) (fillPool frames i p) i next) :
    ∃ q, Concurrent.PoolStep (Activation.Step program) p i q ∧ next = fillPool frames i q := by
  cases step with
  | run found edge =>
    rw [lookup_here, atCode] at found
    obtain ⟨out, inner, rfl⟩ := invert_leaf frames running (Option.some.inj found) edge
    refine ⟨_, .run atCode inner, ?_⟩
    rw [fill_replace, ite_eq_left rfl]

theorem replace_filled_here {frames : List Let} {p : Example18.Pool} {i : Nat}
    {thread : Example18.Thread} {s : Sparse.State} :
    (fillPool frames i p).replace i thread s = p.replace i thread s := by
  unfold fillPool Concurrent.Pool.replace
  congr 1
  apply List.ext_getElem?
  intro j
  by_cases eq : i = j
  · subst j
    simp [List.getElem?_set]
  · simp [List.getElem?_set_ne eq, List.getElem?_modify_ne _ _ eq]

/-- At the result of the hole, a nonempty stack can only bind its innermost let.
Any remaining outer frames stay around the bound expression. -/
theorem selected_return_iff {program : Program} (f : Let) (rest : List Let)
    {p next : Example18.Pool} {i : Nat} {r : Source.Result} (found : p.threads[i]? = some (.inr r)) :
    Concurrent.PoolStep (Activation.Step program) (fillPool (f :: rest) i p) i next ↔
      next = fillPool rest i (p.replace i (asThread (f.tail.bindResult f.binder r)) p.state) := by
  have present : (fillPool [f] i p).threads[i]? = some (.inl (.letE f.binder r.toExpr f.tail)) := by
    rw [lookup_here, found]
    rfl
  rw [show f :: rest = [f] ++ rest from rfl, fill_append]
  constructor
  · intro actual
    obtain ⟨q, inner, rfl⟩ := invert_selected present rfl actual
    cases inner with
    | run atCode leaf =>
      cases Sum.inl.inj (Option.some.inj (atCode.symm.trans present))
      obtain ⟨rfl, rfl⟩ := Callee.result_let_step_iff.mp leaf
      rw [replace_filled_here]
      rfl
  · rintro rfl
    have inner := Concurrent.PoolStep.run present ((Callee.result_let_step_iff (program := program)).mpr ⟨rfl, rfl⟩)
    have lifted := fill_step (frames := rest) (i := i) inner
    rw [replace_filled_here] at lifted
    exact lifted

theorem fill_steps {program : Program} {frames : List Let} {p q : Example18.Pool} {i : Nat}
    {schedule : List Nat} (run : Concurrent.PoolSteps (Activation.Step program) p schedule q) :
    Concurrent.PoolSteps (Activation.Step program) (fillPool frames i p) schedule (fillPool frames i q) := by
  induction run with
  | refl => exact .refl
  | cons first _ ih => exact .cons (fill_step first) ih

theorem fill_replay {program : Program} {frames : List Let} {p q : Example18.Pool} {i : Nat}
    (run : Replay (Activation.Step program) i p q) :
    Replay (Activation.Step program) i (fillPool frames i p) (fillPool frames i q) :=
  let ⟨count, steps⟩ := run
  ⟨count, fill_steps steps⟩

private theorem filled_running (frames : List Let) (e : Source.Expr) :
    ∃ code, fillThread frames (.inl e) = .inl code := by
  induction frames generalizing e with
  | nil => exact ⟨e, rfl⟩
  | cons f fs ih => exact ih (.letE f.binder e f.tail)

theorem safe_unfilled {program : Program} {frames : List Let} {p : Example18.Pool} {i : Nat}
    (canonical : Canonical p i) (safe : Concurrent.PoolSafe (Activation.Step program) (fillPool frames i p)) :
    Concurrent.PoolSafe (Activation.Step program) p := by
  intro _ q run j e found
  have reached := fill_steps (frames := frames) (i := i) run
  by_cases same : i = j
  · subst j
    have running := canonical_steps canonical run e found
    obtain ⟨code, shape⟩ := filled_running frames e
    have atFilled : (fillPool frames i q).threads[i]? = some (.inl code) := by
      rw [lookup_here, found, Option.map_some, shape]
    obtain ⟨out, state, step⟩ := safe reached atFilled
    obtain ⟨_, inner, _⟩ := invert_leaf frames running shape step
    exact ⟨_, _, inner⟩
  · exact safe reached ((lookup_other same).trans found)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
