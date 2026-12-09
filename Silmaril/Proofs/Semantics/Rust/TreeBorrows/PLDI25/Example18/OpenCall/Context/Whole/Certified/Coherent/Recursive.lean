module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Pool

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Recursive

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program Function callExpr seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
  (World allocation_step plug_step trace_append)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
  (Config Simulation Closed Lookup Trace Stream bind_edge call_edge stream_schedules)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
  (MainLookup Installed)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent
  (Adequacy LocalCalls adequacy_with installed_lookup)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
  (expression_trace trace_scheduled)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
  (scheduled_trace)

private def loop : Source.Expr := callExpr "g" (.val [])
private def fnF : Function := ⟨"arg", .var "arg"⟩
private def fnG : Function := ⟨"arg", loop⟩

def program (target : Bool) : Program
  | "main" => some (EmptyMain.main target)
  | "f" => some fnF
  | "g" => some fnG
  | _ => none

private theorem f_apply (value : Source.Result) : fnF.apply value = value.toExpr := by
  simp [fnF, Function.apply, Expr.subst.eq_1]

private theorem g_apply (value : Source.Result) : fnG.apply value = loop := by
  simp [fnG, loop, callExpr, Function.apply, Expr.subst.eq_2, Expr.subst.eq_17, Result.toExpr]

private theorem recur (target : Bool) (arg : Source.Result) (s : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head (program target)) (callExpr "g" arg) s loop s [] := by
  have step := call_edge (program := program target) (name := "g") (fn := fnG) rfl arg s
  rwa [g_apply] at step

private theorem g_body (world : World) : Closed (program true) (program false) world Eq loop loop := by
  let sim : Simulation (program true) (program false) world Eq := {
    related := fun r t s => r = 0 ∧ t.1 = loop ∧ s.1 = loop ∧ world t.2 s.2
    state := fun owns => owns.2.2.2
    finish := by
      rintro _ ⟨a, _⟩ ⟨_, _⟩ _ ⟨_, rfl, _, _⟩ impossible
      cases impossible
    ready := by
      rintro _ ⟨a, t⟩ ⟨_, _⟩ ⟨_, rfl, _, _⟩ _
      exact ⟨(loop, t), allocation_step (recur true (.val []) t)⟩
    advance := by
      rintro _ ⟨a, t⟩ ⟨b, s⟩ ⟨next, back⟩ ⟨rfl, rfl, rfl, held⟩ actual
      have unique : (loop, t) = (next, back) := Entry.Scheduled.primitive_unique (recur true (.val []) t) actual
      rw [← unique]
      exact ⟨1, 0, (loop, s), ⟨loop, s, allocation_step (recur false (.val []) s), rfl, rfl⟩,
        nofun, rfl, rfl, rfl, held⟩ }
  intro t s held
  exact ⟨0, sim, rfl, rfl, rfl, held⟩

private theorem g_lookup (world : Source.Result → Source.Result → World) :
    Lookup (program true) (program false) "g" Eq Eq world := by
  intro found lookup
  have eq : fnG = found := Option.some.inj lookup
  subst found
  refine ⟨fnG, rfl, fun v w _ => ?_⟩
  rw [g_apply, g_apply]
  exact g_body (world v w)

private theorem f_installed : Installed (program true) (program false) Eq "f" := by
  refine ⟨fnF, fnF, rfl, rfl, ?_⟩
  rintro v _ rfl
  rw [f_apply]
  exact .result rfl

private theorem main_lookup (target : Bool) : MainLookup (program target) [] target :=
  ⟨EmptyMain.main target, rfl, EmptyMain.body_subst target (.val [.poison])⟩

theorem recursive_adequacy : Adequacy (program true) (program false) :=
  adequacy_with
    (fun _ _ => ⟨⟨fnF, rfl⟩, ⟨fnG, rfl⟩, installed_lookup f_installed _, fun _ _ => g_lookup _⟩)
    .nil (main_lookup true) (main_lookup false)

private theorem main_edge :
    Source.PrimStep (Entry.Allocation.Head (program true)) EmptyMain.startExpr Sparse.empty
      (EmptyMain.body true) Sparse.empty [] := by
  obtain ⟨fn, found, applied⟩ := main_lookup true
  have step := call_edge found (.val [.poison]) Sparse.empty
  rwa [applied] at step

private theorem reaches_active_loop :
    ∃ (m : PhaseScheduler.Model) (t s : Sparse.State), PhaseScheduler.Active m t s ∧
      Trace (program true) 27 (EmptyMain.startExpr, Sparse.empty) (seq loop m.restGT, t) := by
  let init := EmptyMain.prepared_initial
  obtain ⟨block, t, s, entry, _, framed, _, _, _, _, site, _, _, _⟩ :=
    Entry.Allocation.init_allocate_retag (programT := program true) (programS := program false)
      init.related init.wfT init.wfS init.rootT init.rootS init.byte init.bounds
      EmptyMain.fArg EmptyMain.fArg EmptyMain.gArg EmptyMain.gArg
  let m := Entry.Scheduled.model (program true) (program false) EmptyMain.noWrites Eq Eq EmptyMain.view
    EmptyMain.owners EmptyMain.prepared EmptyMain.referent.location EmptyMain.referent.tag block
    EmptyMain.fArg EmptyMain.fArg EmptyMain.gArg EmptyMain.gArg
  have dispatchF :
      Source.PrimStep (Entry.Allocation.Head (program true))
        (callExpr "f" m.argFT) t m.argFT.toExpr t [] := by
    have step := call_edge (program := program true) (name := "f") (fn := fnF) rfl m.argFT t
    rwa [f_apply] at step
  have afterF : Trace (program true) 2
      (Entry.beforeF m.cell m.call m.argFT m.argGT true, t) (m.restFT, t) :=
    ⟨_, t, plug_step (.letRhs none m.restFT) (allocation_step dispatchF),
      _, t, allocation_step (bind_edge none m.argFT m.restFT t), rfl, rfl⟩
  obtain ⟨t', s', activate, _, active⟩ := PhaseScheduler.activation_runs (m := m)
    (fun _ h => h.elim) ⟨framed, fun _ h => h.elim⟩ site
  have activation : Trace (program true) 4 (m.restFT, t) (m.atGT, t') :=
    expression_trace (leaf := Activation.TraceStep (program true) m.cell m.loc)
      (fun ⟨e, step, thread⟩ => ⟨e, trace_scheduled step, thread⟩) activate rfl rfl
  have dispatchG : Trace (program true) 1 (m.atGT, t') (seq loop m.restGT, t') :=
    ⟨_, t', plug_step (.letRhs none m.restGT) (allocation_step (recur true m.argGT t')), rfl, rfl⟩
  have boot : Trace (program true) 8 (EmptyMain.startExpr, Sparse.empty)
      (EmptyMain.caller true, EmptyMain.prepared) :=
    ⟨_, _, allocation_step main_edge, scheduled_trace (EmptyMain.prepare (program true) true)⟩
  exact ⟨m, t', s', active, trace_append boot
    (trace_append (scheduled_trace entry) (trace_append afterF (trace_append activation dispatchG)))⟩

private theorem actual_target : Concurrent.FairDiverges (Entry.Scheduled.Step (program true)) EmptyMain.start := by
  obtain ⟨m, t, _, _, prefixRun⟩ := reaches_active_loop
  let point : Nat → Config
    | 0 => (EmptyMain.startExpr, Sparse.empty)
    | _ + 1 => (seq loop m.restGT, t)
  let count : Nat → Nat
    | 0 => 27
    | _ + 1 => 1
  have steps (n : Nat) : Trace (program true) (count n) (point n) (point (n + 1)) := by
    cases n with
    | zero => exact prefixRun
    | succ n =>
      exact ⟨_, t, plug_step (.letRhs none m.restGT) (allocation_step (recur true (.val []) t)), rfl, rfl⟩
  have stream : Stream (program true) (EmptyMain.startExpr, Sparse.empty) :=
    ⟨point, count, rfl, steps, fun n => by
      cases n with
      | zero => exact Nat.succ_pos 26
      | succ n => exact Nat.succ_pos 0⟩
  obtain ⟨run, fair, _⟩ := stream_schedules stream
  exact ⟨run, fair⟩

theorem recursive_divergence :
    Concurrent.FairDiverges (Entry.Scheduled.Step (program true)) EmptyMain.start ∧
    Concurrent.FairDiverges (Entry.Scheduled.Step (program false)) EmptyMain.start :=
  ⟨actual_target, recursive_adequacy.fair actual_target⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Recursive
