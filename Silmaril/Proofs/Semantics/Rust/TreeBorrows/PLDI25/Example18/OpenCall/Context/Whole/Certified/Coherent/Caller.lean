module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Plans

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context (World CallOwnership allocation_step cleanup_coherent)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
  (Relates frame let_resume widen prepend call_edge paired_step singleton_adequacy)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
  (caller_world activation_trace trace_scheduled trace_unique)

theorem caller_tail {m : PhaseScheduler.Model} (calls : Certified.Coherent.LocalCalls m)
    (argsF : m.resultRel m.argFT m.argFS) (argsG : m.resultRel m.argGT m.argGS)
    (outside : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1)
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : m.resultRel (.val []) (.val []))
    {t s : Sparse.State} (beforeF : Reserved m t s) :
    Relates m.targetProgram m.sourceProgram (CallerWorld m.targetProgram m.sourceProgram m.scalarRel) m.resultRel
      (Entry.beforeF m.cell m.call m.argFT m.argGT true, t)
      (Entry.beforeF m.cell m.call m.argFS m.argGS false, s) := by
  let outer := CallerWorld m.targetProgram m.sourceProgram m.scalarRel
  obtain ⟨fnF, atF⟩ := calls.f
  obtain ⟨fnG, atG⟩ := calls.g
  have afterActivation {t s : Sparse.State} (held : PhaseScheduler.Active m t s) :
      Relates m.targetProgram m.sourceProgram outer m.resultRel (m.atGT, t) (m.atGS, s) := by
    let start : CallOwnership m m.allowed t s t s := ⟨held, fun _ h => h, Callee.keep_pure _ _ _ t s⟩
    have included {t' s' : Sparse.State} (h : CallOwnership m m.allowed t s t' s') : outer t' s' :=
      caller_world (.cleanup ⟨_, _, PhaseScheduler.CleanupPhase.cleanup h.active⟩)
    apply frame (let_resume (binder := none) (k := m.restGT) (l := m.restGS) ?_) included
      (Context.Coherent.lookup (calls.active t s) atG argsG t s start)
    intro _ _ _ _ _ returned
    exact widen (fun h => caller_world (.cleanup h))
      (cleanup_coherent zero empty (PhaseScheduler.CleanupPhase.cleanup returned.active))
  have afterF {t s : Sparse.State} (held : Reserved m t s) :
      Relates m.targetProgram m.sourceProgram outer m.resultRel (m.restFT, t) (m.restFS, s) := by
    obtain ⟨activeT, activeS, stepsT, stepsS, active⟩ :=
      PhaseScheduler.activation_runs outside held.framed held.site
    exact prepend trace_scheduled trace_scheduled trace_unique
      (fun first second => caller_world (.activating first second active))
      (afterActivation active) (activation_trace stepsT rfl rfl) (activation_trace stepsS rfl rfl)
  exact frame (let_resume (binder := none) (k := m.restFT) (l := m.restFS) (fun _ returned => afterF returned))
    (fun owns => caller_world (.reserved owns)) (Context.Coherent.lookup calls.reserved atF argsF t s beforeF)

private theorem body {target source : Program} (calls : Certified.Coherent.CallsAtEntry target source) :
    Relates target source (EmptyMain.BootWorld target source) Eq
      (EmptyMain.body true, Sparse.empty) (EmptyMain.body false, Sparse.empty) := by
  let init := EmptyMain.prepared_initial
  obtain ⟨block, atFT, atFS, runT, runS, framed, _, _, _, _, site, fresh, _, _⟩ :=
    Entry.Allocation.init_allocate_retag (programT := target) (programS := source)
      init.related init.wfT init.wfS init.rootT init.rootS init.byte init.bounds
      EmptyMain.fArg EmptyMain.fArg EmptyMain.gArg EmptyMain.gArg
  let m := Entry.Scheduled.model target source EmptyMain.noWrites Eq Eq EmptyMain.view EmptyMain.owners
    EmptyMain.prepared EmptyMain.referent.location EmptyMain.referent.tag block
    EmptyMain.fArg EmptyMain.fArg EmptyMain.gArg EmptyMain.gArg
  have beforeF : Reserved m atFT atFS := ⟨⟨framed, fun _ h => h.elim⟩, site⟩
  have tail := caller_tail (calls block fresh) rfl rfl (fun _ h => h.elim) rfl rfl beforeF
  have atCaller : Relates target source (CallerWorld target source Eq) Eq
      (EmptyMain.caller true, EmptyMain.prepared) (EmptyMain.caller false, EmptyMain.prepared) :=
    prepend allocation_step allocation_step Entry.Scheduled.primitive_unique
      (fun left right => caller_world (.entry left right beforeF)) tail runT runS
  exact prepend allocation_step allocation_step Entry.Scheduled.primitive_unique
    (fun left right => Or.inr ⟨_, _, _, left, right⟩) (widen Or.inl atCaller)
    (EmptyMain.prepare target true) (EmptyMain.prepare source false)

private theorem dispatch {table : Program} {frames : List Source.Frame} {side : Bool}
    (lookup : MainLookup table frames side) :
    Source.PrimStep (Entry.Allocation.Head table) EmptyMain.startExpr Sparse.empty
      (Source.fill frames (EmptyMain.body side)) Sparse.empty [] := by
  obtain ⟨fn, found, applied⟩ := lookup
  have step := call_edge found (.val [.poison]) Sparse.empty
  rw [applied] at step
  exact step

theorem main_match_with {target source : Program} {k l : List Source.Frame}
    (calls : Certified.Coherent.CallsAtEntry target source) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Relates target source (EmptyMain.BootWorld target source) Eq
      (EmptyMain.startExpr, Sparse.empty) (EmptyMain.startExpr, Sparse.empty) :=
  paired_step (.inr ⟨_, _, _, EmptyMain.prepare target true, EmptyMain.prepare source false⟩)
    (dispatch mainT) (allocation_step (dispatch mainS)) (fill wrappers (body calls))

theorem adequacy_with {target source : Program} {k l : List Source.Frame}
    (calls : Certified.Coherent.CallsAtEntry target source) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Certified.Coherent.Adequacy target source := by
  obtain ⟨_, _, witness⟩ := main_match_with calls wrappers mainT mainS
  obtain ⟨fair, returns, safe⟩ := singleton_adequacy witness
  refine ⟨⟨safe, ?_⟩, fair⟩
  intro _ _ _ run atResult
  obtain ⟨schedule, last, _, matched, seen, _, rfl⟩ := returns run atResult
  exact ⟨schedule, last, matched, seen⟩

theorem adequacy {target source : Program} {k l : List Source.Frame}
    (calls : PureCalls target source Eq) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Certified.Coherent.Adequacy target source :=
  adequacy_with (fun _ _ => pure_calls calls) wrappers mainT mainS

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent
