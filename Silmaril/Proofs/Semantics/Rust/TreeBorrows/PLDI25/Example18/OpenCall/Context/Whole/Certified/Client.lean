module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Harness
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Pool

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
  (expression_trace trace_scheduled cleanup_terminates)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
  (scheduled_trace replay)

@[expose] def answer : Source.Result := .val [.integer 42]

private def forward (name : String) : Function :=
  ⟨"arg", .call (.val [.function name]) (.var "arg")⟩

private def leaf (side : Bool) : Function := EmptyMain.callee (!side)

private def observe : Function := ⟨"arg", answer.toExpr⟩

private def letFrame : Source.Frame := .letRhs (some "answer") (.var "answer")
private def callFrame : Source.Frame := .callR (.val [.function "observe"])
private def frames : List Source.Frame := [letFrame, callFrame]

/-- The unrelated entries may be different on the two sides. All the used
definitions are resolved through this installed table, including both helpers. -/
def installNested (ambient : Program) (side : Bool) : Program
  | "main" => some ⟨"main_arg", Source.fill frames (EmptyMain.body side)⟩
  | "f" => some (forward "helper")
  | "helper" => some (forward "leaf")
  | "g" => some (forward "leaf")
  | "leaf" => some (leaf side)
  | "observe" => some observe
  | name => ambient name

private theorem forward_apply (name : String) (v : Source.Result) :
    (forward name).apply v = callExpr name v := by
  simp [forward, Function.apply, callExpr, Expr.subst.eq_1, Expr.subst.eq_2, Expr.subst.eq_17]

private theorem leaf_apply (side : Bool) (v : Source.Result) :
    (leaf side).apply v = if side then v.toExpr else seq (.val []) v.toExpr := by
  cases side <;> simp [leaf, EmptyMain.callee, Function.apply, seq, Expr.subst.eq_1,
    Expr.subst.eq_13, Expr.subst.eq_17]

private theorem observe_apply (r : Source.Result) : observe.apply r = answer.toExpr :=
  Expr.subst.eq_17 ..

private theorem pure_leaf (ambientT ambientS : Program) (r : Source.Result) :
    PurePlan (installNested ambientT true) (installNested ambientS false) Eq (callExpr "leaf" r) (callExpr "leaf" r) := by
  apply PurePlan.call (fnT := leaf true) (fnS := leaf false) rfl rfl rfl
  rw [leaf_apply, leaf_apply]
  exact .sourceLet (.val []) (.result rfl)

private theorem installed_calls (ambientT ambientS : Program) : PureCalls (installNested ambientT true) (installNested ambientS false) Eq := by
  constructor
  · refine ⟨forward "helper", forward "helper", rfl, rfl, ?_⟩
    rintro r _ rfl
    rw [forward_apply]
    apply PurePlan.call (fnT := forward "leaf") (fnS := forward "leaf") rfl rfl rfl
    rw [forward_apply]
    exact pure_leaf ambientT ambientS r
  · refine ⟨forward "leaf", forward "leaf", rfl, rfl, ?_⟩
    rintro r _ rfl
    rw [forward_apply]
    exact pure_leaf ambientT ambientS r

private theorem installed_main (ambient : Program) (side : Bool) : MainLookup (installNested ambient side) frames side := by
  refine ⟨_, rfl, ?_⟩
  simp [Function.apply, frames, Source.fill, Source.Frame.fill, letFrame, callFrame, Expr.subst.eq_1,
    Expr.subst.eq_2, Expr.subst.eq_13, Expr.subst.eq_17, EmptyMain.body_subst]

private theorem compatible (ambientT ambientS : Program) :
    List.Forall₂ (Wrapper (installNested ambientT true) (installNested ambientS false) Eq) frames frames := by
  refine .cons (.letRhs ?_) (.cons (.callR (fnT := observe) (fnS := observe) rfl rfl ?_) .nil)
  · rintro r _ rfl
    change PurePlan _ _ Eq ((.var "answer" : Source.Expr).subst "answer" r) ((.var "answer" : Source.Expr).subst "answer" r)
    simp only [Expr.subst.eq_1, ite_true]
    exact .result rfl
  · intro v w _
    rw [observe_apply v, observe_apply w]
    exact .result rfl

theorem nested_context (ambientT ambientS : Program) : Adequacy (installNested ambientT true) (installNested ambientS false) :=
  adequacy (installed_calls ambientT ambientS) (compatible ambientT ambientS)
    (installed_main ambientT true) (installed_main ambientS false)

theorem nested_coherent_context (ambientT ambientS : Program) :
    Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Adequacy
      (installNested ambientT true) (installNested ambientS false) :=
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.adequacy
    (installed_calls ambientT ambientS) (compatible ambientT ambientS)
    (installed_main ambientT true) (installed_main ambientS false)

theorem nested_coherent_witness (ambientT ambientS : Program) :
    Context.Coherent.Relates (installNested ambientT true) (installNested ambientS false)
      (EmptyMain.BootWorld (installNested ambientT true) (installNested ambientS false)) Eq
      (EmptyMain.startExpr, Sparse.empty) (EmptyMain.startExpr, Sparse.empty) :=
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.main_match_with
    (fun _ _ => Certified.Coherent.pure_calls (installed_calls ambientT ambientS)) (compatible ambientT ambientS)
    (installed_main ambientT true) (installed_main ambientS false)

theorem peer_lookup (ambient : Program) (side : Bool) :
    installNested ambient side "spinPeer" = ambient "spinPeer" :=
  by simp [installNested]

private theorem forward_step {table : Program} {name next : String}
    (atName : table name = some (forward next)) (arg : Source.Result) (state : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head table) (callExpr name arg) state (callExpr next arg) state [] :=
  ⟨[], _, _, rfl, (forward_apply next arg).symm, .entry (.openCall (.pure (.callPS atName)))⟩

private theorem leaf_step (ambient : Program) (arg : Source.Result) (state : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head (installNested ambient true))
      (callExpr "leaf" arg) state arg.toExpr state [] :=
  ⟨[], _, _, rfl, (leaf_apply true arg).symm, .entry (.openCall (.pure (.callPS rfl)))⟩

private theorem run_call {table : Program} {n : Nat} {a : Source.Expr} {r : Source.Result} {state : Sparse.State}
    (trace : Source.Steps (Entry.Allocation.Head table) n a state r.toExpr state) (rest : Source.Expr) :
    Source.Steps (Entry.Allocation.Head table) (n + 1) (seq a rest) state rest state := by
  have atResult : r.toExpr.toResult = some r := by cases r <;> rfl
  have bind : Source.PrimStep (Entry.Allocation.Head table) (seq r.toExpr rest) state rest state [] :=
    ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind atResult))⟩
  exact trace_append (plug_trace (.letRhs none rest) trace) ⟨_, _, bind, rfl, rfl⟩

private theorem target_caller (ambientT ambientS : Program) :
    ∃ n state, Source.Steps (Entry.Scheduled.Head (installNested ambientT true)) n
      (EmptyMain.caller true) EmptyMain.prepared (.val []) state := by
  let target := installNested ambientT true
  let source := installNested ambientS false
  let init := EmptyMain.prepared_initial
  obtain ⟨block, t, s, entry, _, held, _, _, _, _, site, _, _, _⟩ :=
    Entry.Allocation.init_allocate_retag (programT := target) (programS := source)
      init.related init.wfT init.wfS init.rootT init.rootS init.byte init.bounds
      EmptyMain.fArg EmptyMain.fArg EmptyMain.gArg EmptyMain.gArg
  let m := Entry.Scheduled.model target source EmptyMain.noWrites Eq Eq EmptyMain.view EmptyMain.owners
    EmptyMain.prepared EmptyMain.referent.location EmptyMain.referent.tag block
    EmptyMain.fArg EmptyMain.fArg EmptyMain.gArg EmptyMain.gArg
  have f : Source.Steps (Entry.Allocation.Head target) 3 (callExpr "f" m.argFT) t m.argFT.toExpr t :=
    ⟨_, _, forward_step (next := "helper") rfl m.argFT t,
      _, _, forward_step (next := "leaf") rfl m.argFT t, _, _, leaf_step ambientT m.argFT t, rfl, rfl⟩
  obtain ⟨t', s', activation, _, active⟩ := PhaseScheduler.activation_runs (m := m)
    (fun _ bad => bad.elim) ⟨held, fun _ bad => bad.elim⟩ site
  have activate : Source.Steps (Entry.Scheduled.Head target) 4 m.restFT t m.atGT t' :=
    expression_trace (leaf := Activation.TraceStep target m.cell m.loc)
      (fun ⟨out, step, thread⟩ => ⟨out, trace_scheduled step, thread⟩) activation rfl rfl
  have g : Source.Steps (Entry.Allocation.Head target) 2 (callExpr "g" m.argGT) t' m.argGT.toExpr t' :=
    ⟨_, _, forward_step (next := "leaf") rfl m.argGT t', _, _, leaf_step ambientT m.argGT t', rfl, rfl⟩
  obtain ⟨state, cleanup⟩ := cleanup_terminates active rfl
  exact ⟨_, state, trace_append (scheduled_trace entry) (trace_append (scheduled_trace (run_call f m.restFT))
    (trace_append activate (trace_append (scheduled_trace (run_call g m.restGT)) cleanup)))⟩

theorem observes_answer (ambientT ambientS : Program) :
    ∃ targetSchedule sourceSchedule lastT lastS,
      Concurrent.PoolSteps (Entry.Scheduled.Step (installNested ambientT true)) EmptyMain.start targetSchedule lastT ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step (installNested ambientS false)) EmptyMain.start sourceSchedule lastS ∧
      lastT.threads[0]? = some (.inr answer) ∧ lastS.threads[0]? = some (.inr answer) := by
  let target := installNested ambientT true
  obtain ⟨n, state, caller⟩ := target_caller ambientT ambientS
  obtain ⟨fn, lookup, applied⟩ := installed_main ambientT true
  have main : Source.PrimStep (Entry.Allocation.Head target) EmptyMain.startExpr Sparse.empty
      (Source.fill frames (EmptyMain.body true)) Sparse.empty [] :=
    ⟨[], _, _, rfl, applied.symm, .entry (.openCall (.pure (.callPS lookup)))⟩
  have body := plug_trace callFrame (plug_trace letFrame
    (trace_append (scheduled_trace (EmptyMain.prepare target true)) caller))
  have reduced : (.var "answer" : Source.Expr).bindResult (some "answer") (.val []) = .val [] := by
    simp [Expr.bindResult, Expr.subst.eq_1, Result.toExpr]
  have bind : Source.PrimStep (Entry.Allocation.Head target)
      (letFrame.fill (.val [])) state (.val []) state [] :=
    ⟨[], _, _, rfl, reduced.symm, .entry (.copyBind (.bind rfl))⟩
  have observeStep : Source.PrimStep (Entry.Allocation.Head target)
      (callFrame.fill (.val [])) state answer.toExpr state [] :=
    ⟨[], _, _, rfl, (observe_apply (.val [])).symm,
      .entry (.openCall (.pure (.callPS (name := "observe") (arg := .val []) (fn := observe) rfl)))⟩
  have tail : Source.Steps (Entry.Scheduled.Head target) 2 (callFrame.fill (letFrame.fill (.val []))) state
      answer.toExpr state :=
    ⟨_, _, plug_step callFrame (allocation_step bind), _, _, allocation_step observeStep, rfl, rfl⟩
  have trace := trace_append body tail
  have run := replay
    (show Source.Steps (Entry.Scheduled.Head target) (7 + n + 2 + 1) EmptyMain.startExpr Sparse.empty answer.toExpr state
      from ⟨_, _, allocation_step main, trace⟩)
  have atResult : (PhaseScheduler.runtimePool (asThread answer.toExpr, state)).threads[0]? = some (.inr answer) := rfl
  obtain ⟨sourceSchedule, lastS, sourceRun, seen⟩ := (nested_coherent_context ambientT ambientS).toAdequacy.returns run atResult
  exact ⟨_, sourceSchedule, _, lastS, run, sourceRun, atResult, seen⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
