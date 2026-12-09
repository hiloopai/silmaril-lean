module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Thms
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Bridge
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Trace
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Prefix

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program seq callExpr overwrite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context (allocation_step plug_step trace_append)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent (call_edge bind_edge)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model Active CleanupPhase afterFree)
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate StablePermit)
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Entry.Allocation (withCell)
open Entry.Interleaved.FinitePools.Readers
open Concurrent (PoolStep PoolSteps FairDiverges)

@[expose] def place : Sparse.Place := Allocation.cell EmptyMain.prepared 2
@[expose] def old : Sparse.Scalar := .integer 7
@[expose] def new : Sparse.Scalar := .integer 23
def table : Program := Loop.install (fun _ => some ⟨"unused", .val []⟩) place new

@[expose] def prepared : Sparse.State := withCell EmptyMain.prepared 2 old
def model (b : Block) : Model :=
  Scheduled.model table table EmptyMain.noWrites Eq Eq EmptyMain.view EmptyMain.owners
    prepared EmptyMain.referent.location EmptyMain.referent.tag b (.val []) (.val []) (.val []) (.val [])

theorem fresh_peer : Allocation.FreshBlock EmptyMain.prepared.heap 2 := by
  constructor
  · intro ⟨b, off⟩ atLoc
    by_cases atRoot : (b, off) = (1, 0)
    · cases atRoot
      decide
    · simp [EmptyMain.prepared, withCell, atRoot, Sparse.empty] at atLoc
  · exact .inr ⟨(1, 0), rfl, rfl⟩

theorem prepared_permit : StablePermit place prepared := by
  refine ⟨⟨rfl, ⟨old, rfl⟩, ⟨[Allocation.root 1], rfl, ?_⟩⟩, ?_⟩
  · simp [place, EmptyMain.prepared, withCell, Sparse.empty, Allocation.cell,
      ProtectedWrite.write, ProtectedWrite.writeItem, ProtectedWrite.writeAt,
      Sparse.Place.offsets, Sparse.Item.effective, Allocation.root, Sparse.ItemInfo.path,
      accessRelation, protectorActive, applyAccessPerm, applyAccessPermInner, afterAccessInit,
      Relation.isLocal]
    funext off
    by_cases atZero : off = 0 <;> simp [atZero]
  · intro tree lookup item member
    have eq : some [Allocation.root 1] = some tree := lookup
    rw [← Option.some.inj eq] at member
    obtain rfl := List.mem_singleton.mp member
    rfl

theorem prepared_related : StateRel Eq EmptyMain.view EmptyMain.owners prepared prepared := by
  refine ⟨fun _ => rfl, ?_, rfl, rfl, rfl, fun _ _ => .inl (fun v hv => ⟨v, hv, rfl⟩), ?_, ?_⟩
  · intro b
    by_cases second : b = 2
    · subst b
      intro off
      exact ⟨rfl, fun a ha c hc _ => by
        change a ∈ [(Allocation.root 1).project off] at ha
        change c ∈ [(Allocation.root 1).project off] at hc
        rw [List.mem_singleton.mp ha, List.mem_singleton.mp hc]
        exact ⟨rfl, .refl _⟩⟩
    · have eq : prepared.blocks b = EmptyMain.prepared.blocks b := by
        simp [prepared, withCell, replaceBlock, second]
      rw [eq]
      exact EmptyMain.prepared_initial.related.blocks b
  · simp [EmptyMain.owners]
  · simp [CallMap.uniqueOwner, EmptyMain.owners]

private theorem separate {b : Block} (fresh : Allocation.FreshBlock prepared.heap b) :
    Separate (model b) place := by
  have beyond := fresh.above place.location (by rfl)
  change 2 < b at beyond
  refine ⟨Nat.ne_of_lt beyond, show 2 ≠ 1 from by decide, ?_⟩
  intro privateAt
  rcases privateAt with localAt | ⟨_, _, _, active, _⟩
  · rcases localAt with same | impossible
    · exact (Nat.ne_of_lt beyond)
        (congrArg Prod.fst same)
    · cases impossible
  · cases active

private theorem loop_tables (b : Block) : Loop.Tables (model b) place new new :=
  ⟨rfl, rfl, rfl⟩

private theorem lift_edges {head : Source.HeadRelation}
    (lift : ∀ {a b t s}, Source.PrimStep head a t b s [] →
      Source.PrimStep (Scheduled.Head table) a t b s [])
    {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (steps : Source.Steps head n a t b s) : Source.Steps (Scheduled.Head table) n a t b s := by
  induction n generalizing a t with
  | zero => exact steps
  | succ n ih =>
    obtain ⟨out, next, edge, rest⟩ := steps
    exact ⟨out, next, lift edge, ih rest⟩

def entry (target : Bool) : Example18.Pool :=
  physical (Allocation.entryExpr EmptyMain.pointer (.val []) (.val []) target) Loop.call prepared

private theorem void_call (name : String) (other : name ≠ "spin") (rest : Source.Expr) (state : Sparse.State) :
    Source.Steps (Scheduled.Head table) 2 (seq (callExpr name (.val [])) rest) state rest state := by
  have lookup : table name = some ⟨"unused", .val []⟩ := by simp [table, Loop.install, other]
  have call := allocation_step (plug_step (.letRhs none rest) (call_edge lookup (.val []) state))
  simp only [OpenCall.Function.apply, Expr.subst.eq_17] at call
  have discard := allocation_step (bind_edge (program := table) none (.val []) rest state)
  exact ⟨seq (.val []) rest, state, call, rest, state, discard, rfl, rfl⟩

private theorem literal_prefix {b : Block} {atF finish : Sparse.State} {target : Bool}
    (front : Source.Steps (Allocation.Head table) 12
      (Allocation.entryExpr EmptyMain.pointer (.val []) (.val []) target) prepared
      (Entry.beforeF (model b).cell (model b).call (.val []) (.val []) target) atF)
    (activation : Concurrent.LocalSteps (Activation.TraceStep table (model b).cell (model b).loc) 4
      (asThread (if target then (model b).restFT else (model b).restFS)) atF
      (asThread (if target then (model b).atGT else (model b).atGS)) finish) :
    PoolSteps (Scheduled.Step table) (entry target) (List.replicate 20 0)
      (physical (if target then (model b).restGT else (model b).restGS) Loop.call finish) := by
  let m := model b
  let afterF := if target then m.restFT else m.restFS
  let atG := if target then m.atGT else m.atGS
  let afterG := if target then m.restGT else m.restGS
  have fromF : Source.Steps (Scheduled.Head table) 2
      (Entry.beforeF m.cell m.call (.val []) (.val []) target) atF afterF atF := by
    cases target <;> exact void_call "f" (by decide) _ _
  have toG : Source.Steps (Scheduled.Head table) 4 afterF atF atG finish :=
    lift_edges Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.trace_scheduled
      (Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.activation_trace
        activation rfl rfl)
  have fromG : Source.Steps (Scheduled.Head table) 2 atG finish afterG finish := by
    cases target <;> exact void_call "g" (by decide) _ _
  have replay := EmptyMain.local_replay (trace_append (lift_edges allocation_step front)
    (trace_append fromF (trace_append toG fromG)))
  exact replay.toPool (pool := entry target) (i := 0) rfl

/-- Derive the post-g world using the actual entry/retag and activation
rules on two preallocated roots. The second root keeps its exact byte. -/
private theorem setup :
    ∃ b t s, Separate (model b) place ∧ Active (model b) t s ∧
      Permits place t s ∧ t.heap place.location = some old ∧
      PoolSteps (Scheduled.Step table) (entry true) (List.replicate 20 0)
        (physical (model b).restGT Loop.call t) ∧
      PoolSteps (Scheduled.Step table) (entry false) (List.replicate 20 0)
        (physical (model b).restGS Loop.call s) := by
  have wf := Allocation.state_with_cell_wf EmptyMain.prepared_initial.wfT fresh_peer old
  have root : Entry.RootReferent prepared EmptyMain.referent.location EmptyMain.referent.tag :=
    ⟨rfl, _, rfl, rfl⟩
  obtain ⟨b, atFT, atFS, runT, runS, framed, _, _, _, _, site, fresh, keepT, keepS⟩ :=
    Allocation.init_allocate_retag (programT := table) (programS := table) prepared_related wf wf root root
      (fun v hv => ⟨v, hv, rfl⟩) (by simp [Entry.OwnersBelow, EmptyMain.owners])
      (.val []) (.val []) (.val []) (.val [])
  let m := model b
  have sep := separate fresh
  have permit_after {after : Sparse.State}
      (keep : Entry.Outside m.loc.1 m.cell.location.1 (Entry.initCall prepared) after) :
      StablePermit place after :=
    PhaseScheduler.Peer.Reciprocal.preserve_permit (before := prepared)
      ⟨keep.heap _ sep.protectedBlock sep.pointerBlock, keep.blocks _ sep.protectedBlock sep.pointerBlock⟩
      prepared_permit
  have world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location
      m.loc (.reserved false) atFT atFS := ⟨framed, fun _ no => no.elim⟩
  obtain ⟨t, s, activationT, activationS, active⟩ :=
    _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.activation_runs
      (m := m) (fun _ no => False.elim no) world site
  obtain ⟨_, oldT, permitT⟩ :=
    PhaseScheduler.Peer.transport_activation new sep (permit_after keepT).toPermit activationT
  obtain ⟨_, oldS, permitS⟩ :=
    PhaseScheduler.Peer.transport_activation new sep (permit_after keepS).toPermit activationS
  -- Activation retains the exact unprotected tree as well as its byte.
  have tree {prog : Program} {n : Nat} {a c : Thread} {before after : Sparse.State}
      (run : Concurrent.LocalSteps (Activation.TraceStep prog m.cell m.loc) n a before c after) :
      after.blocks place.location.1 = before.blocks place.location.1 :=
    (PhaseScheduler.Peer.Trace.run new sep.pointerBlock sep.protectedBlock run).2.2.1
  have clear {prog : Program} {n : Nat} {a c : Thread} {before after : Sparse.State}
      (run : Concurrent.LocalSteps (Activation.TraceStep prog m.cell m.loc) n a before c after)
      (perm : StablePermit place before) : PhaseScheduler.Peer.Unprotected place after := by
    intro tree' found
    rw [tree run] at found
    exact perm.unprotected _ found
  exact ⟨b, t, s, sep, active, ⟨⟨permitT, clear activationT (permit_after keepT)⟩,
    ⟨permitS, clear activationS (permit_after keepS)⟩⟩,
    oldT.trans (keepT.heap _ sep.protectedBlock sep.pointerBlock),
    literal_prefix (b := b) (target := true) runT activationT,
    literal_prefix (b := b) (target := false) runS activationS⟩

private theorem change_then_return {b : Block} {t s : Sparse.State}
    (sep : Separate (model b) place) (held : Active (model b) t s) (permits : Permits place t s) :
    let m := model b
    let start := physical m.restGT Loop.call t
    ∃ middle final,
      PoolSteps (Scheduled.Step table) start [1, 0, 1] middle ∧
      middle.threads[0]? = some (.inl (afterFree m.call)) ∧ middle.state.heap place.location = some new ∧
      PoolSteps (Scheduled.Step table) middle [1, 0, 0, 0] (Loop.parked final) ∧
      StablePermit place final := by
  let m := model b
  have initial : CleanupPhase m (asThread m.restGT, t) (asThread m.restGS, s) := .cleanup held
  have freeExpr : asThread m.restGT = .inl (freeThenExit m.cell.location m.cell.tag m.call) :=
    rfl
  have running : asThread m.restGT = .inl m.restGT := rfl
  let zero : m.scalarRel (.integer 0) (.integer 0) := rfl
  have ready := _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.cleanup_progress
    zero initial running
  have existsFree := ready
  obtain ⟨thread, after, free⟩ := existsFree
  have freeActual := (Scheduled.activation_step_iff ready).mpr free
  have freeRaw := free
  rw [Sum.inl.inj (running.symm.trans freeExpr)] at freeRaw
  obtain ⟨rfl, rfl⟩ := PhaseScheduler.Steps.free_step_inv freeRaw
  obtain ⟨_, peer, afterS, _, phase, _, frame⟩ :=
    PhaseScheduler.cleanup_step_separate zero initial running free
  have kept := frame place sep permits.1.unprotected permits.2.unprotected
  have beforeWrite : Permits place _ _ :=
    ⟨PhaseScheduler.Peer.Reciprocal.preserve_permit kept.1 permits.1,
      PhaseScheduler.Peer.Reciprocal.preserve_permit kept.2 permits.2⟩
  let afterWrite := overwrite (freeCell t m.cell.location) place.location new
  have post := _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.cleanup_frame sep (v := new) (w := new) rfl beforeWrite phase .store
  have atPhase : CleanupPhase m (.inl (afterFree m.call), afterWrite)
      (peer, overwrite afterS place.location new) := post
  have reset := Loop.bind (program := table) afterWrite
  have afterPermit := overwrite_permit beforeWrite.1 new
  have finishing : ∃ final, Concurrent.LocalSteps (Activation.Step table) 3 (.inl (afterFree m.call))
      afterWrite (.inr (.val [])) final ∧ StablePermit place final := by
    cases atPhase with
    | published rel pub wf prot =>
      obtain ⟨⟨last, ends⟩, _⟩ := match_published_exit rel pub wf prot
      have edge := Activation.after_g_to_step (program := table) (Or.inl (step_to_suffix ends))
      have atExit : CleanupPhase m (.inl (Example18.exit m.call), afterWrite) _ :=
        .exit rel pub wf prot
      obtain ⟨_, _, _, _, _, _, kept⟩ :=
        PhaseScheduler.cleanup_step_separate zero atExit rfl edge
      exact ⟨last, .cons (PhaseScheduler.Steps.let_step _ _) (.cons edge
        (.cons (PhaseScheduler.Steps.let_step _ _) .refl)),
        PhaseScheduler.Peer.Reciprocal.preserve_permit
          (kept place sep afterPermit.unprotected
            (overwrite_permit beforeWrite.2 new).unprotected).1 afterPermit⟩
  obtain ⟨final, finish, finalPermit⟩ := finishing
  obtain ⟨out, atOut, trace⟩ := Suffix.trace_of_activation finish (a := afterFree m.call) rfl
  have tail := EmptyMain.local_replay trace
  rw [atOut] at tail
  refine ⟨physical (afterFree m.call) Loop.discard afterWrite, final, ?_, rfl, ?_, ?_, finalPermit⟩
  · exact .cons (.run (i := 1) rfl (Loop.dispatch (loop_tables b).target t))
      (.cons (.run (i := 0) rfl freeActual)
      (.cons (.run (i := 1) rfl (Loop.store (v := new) beforeWrite.1.toPermit)) .refl))
  · simp [physical, afterWrite, overwrite]
  · exact .cons (.run (i := 1) rfl reset) (tail.toPool (pool := physical (afterFree m.call) Loop.call afterWrite) (i := 0) rfl)

theorem interleaved_client :
    ∃ (b : Block) (t s : Sparse.State) (middle : Example18.Pool) (final : Sparse.State),
      let m := model b
      let target := physical m.restGT Loop.call t
      let source := physical m.restGS Loop.call s
      PoolSteps (Scheduled.Step table) (entry true) (List.replicate 20 0) target ∧
      PoolSteps (Scheduled.Step table) (entry false) (List.replicate 20 0) source ∧
      t.heap place.location = some old ∧
      PoolSteps (Scheduled.Step table) target [1, 0, 1] middle ∧
      middle.threads[0]? = some (.inl (afterFree m.call)) ∧ middle.state.heap place.location = some new ∧
      PoolSteps (Scheduled.Step table) middle [1, 0, 0, 0] (Loop.parked final) ∧
      FairDiverges (Scheduled.Step table) target ∧ FairDiverges (Scheduled.Step table) source ∧
      ∃ schedule last, PoolSteps (Scheduled.Step table) source schedule last ∧
        last.threads[0]? = some (.inr (.val [])) := by
  obtain ⟨b, t, s, sep, active, permits, atOld, entryT, entryS⟩ := setup
  let m := model b
  obtain ⟨middle, final, first, running, atNew, tail, permit⟩ := change_then_return sep active permits
  have pre : PoolSteps (Scheduled.Step table) (physical m.restGT Loop.call t)
      ([1, 0, 1] ++ [1, 0, 0, 0]) (Loop.parked final) := by
    cases first with
    | cons first rest =>
      cases rest with
      | cons second rest =>
        cases rest with
        | cons third empty =>
          cases empty
          exact .cons first (.cons second (.cons third tail))
  have fair := Loop.fair_after_prefix (loop_tables b).target permit pre (by
    intro i ⟨_, atI⟩
    match i with
    | 0 | 1 => simp
    | i + 2 => simp [physical] at atI)
  obtain ⟨matchedFair, returns, _⟩ :=
    mixed_adequacy sep rfl (loop_tables b) (.cleanup active) permits .dispatch
  exact ⟨b, t, s, middle, final, entryT, entryS, atOld, first, running, atNew, tail, fair, matchedFair fair, returns pre rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Client
