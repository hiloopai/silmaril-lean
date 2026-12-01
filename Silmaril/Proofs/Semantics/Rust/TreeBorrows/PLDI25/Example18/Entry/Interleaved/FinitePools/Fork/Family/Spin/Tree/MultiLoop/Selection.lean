module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (Plans maskPlans)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (FrameTransport)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (StablePermit)
open OpenCall (Program overwrite)
open Concurrent (Reducible)

private theorem code_subst (loop : Site) (target : Bool) (ops : List Store) :
    (loop.code target ops).subst "unused" (.val []) = loop.code target ops := by
  induction ops with
  | nil => simp [Site.code, Site.call, OpenCall.callExpr, Expr.subst, Result.toExpr]
  | cons store rest ih => simp [Site.code, OpenCall.seq, Callee.store, Expr.subst, ih]

private theorem dispatch_primitive {program : Program} {loop : Site} {target : Bool}
    (installed : program loop.name = some (loop.fn target)) (s : Sparse.State) :
    Source.PrimStep (Allocation.Head program) loop.call s (loop.body target) s [] := by
  have evaluated : (loop.fn target).apply (.val []) = loop.body target := by
    exact code_subst loop target loop.stores
  exact ⟨[], _, _, rfl, evaluated.symm, .entry (.openCall (.pure (.callPS installed)))⟩

theorem dispatch {program : Program} {loop : Site} {target : Bool}
    (installed : program loop.name = some (loop.fn target)) (s : Sparse.State) :
    Scheduled.Step program s loop.call (.inl (loop.body target)) s := by
  obtain ⟨k, a, b, h, j, rule⟩ := dispatch_primitive installed s
  exact ⟨_, ⟨k, a, b, h, j, Or.inl rule⟩, rfl⟩

private theorem dispatch_inv {program : Program} {loop : Site} {target : Bool}
    {s s' : Sparse.State} {next : Thread} (installed : program loop.name = some (loop.fn target))
    (step : Scheduled.Step program s loop.call next s') :
    next = .inl (loop.body target) ∧ s' = s := by
  obtain ⟨out, actual, rfl⟩ := step
  have same := Scheduled.primitive_unique (dispatch_primitive installed s) actual
  cases same
  exact ⟨rfl, rfl⟩

theorem store {program : Program} {loop : Site} {target : Bool}
    {op : Store} {rest : List Store} {s : Sparse.State} (permit : StablePermit op.place s) :
    Scheduled.Step program s (loop.code target (op :: rest)) (.inl (loop.discard target rest))
      (overwrite s op.place.location (op.value target)) :=
  lift_step (PhaseScheduler.Peer.store_step (op.value target) (loop.code target rest) permit.toPermit)

private theorem store_inv {program : Program} {loop : Site} {target : Bool}
    {op : Store} {rest : List Store} {s s' : Sparse.State} {next : Thread}
    (permit : StablePermit op.place s) (step : Scheduled.Step program s (loop.code target (op :: rest)) next s') :
    next = .inl (loop.discard target rest) ∧ s' = overwrite s op.place.location (op.value target) :=
  PhaseScheduler.Peer.store_inv permit.toPermit ((Scheduled.activation_step_iff
    ⟨_, _, PhaseScheduler.Peer.store_step (op.value target) (loop.code target rest) permit.toPermit⟩).mp step)

private theorem thread_of_code (loop : Site) (target : Bool) (rest : List Store) :
    asThread (loop.code target rest) = .inl (loop.code target rest) := by
  cases rest <;> rfl

theorem bind {program : Program} (loop : Site) (target : Bool) (rest : List Store) (s : Sparse.State) :
    Scheduled.Step program s (loop.discard target rest) (.inl (loop.code target rest)) s := by
  rw [← thread_of_code loop target rest]
  exact lift_step (PhaseScheduler.Steps.let_step s (loop.code target rest))

private theorem bind_inv {program : Program} {loop : Site} {target : Bool} {rest : List Store}
    {s s' : Sparse.State} {next : Thread} (step : Scheduled.Step program s (loop.discard target rest) next s') :
    next = .inl (loop.code target rest) ∧ s' = s := by
  rw [← thread_of_code loop target rest]
  exact PhaseScheduler.Steps.let_step_inv ((Scheduled.activation_step_iff
    ⟨_, _, PhaseScheduler.Steps.let_step s (loop.code target rest)⟩).mp step)

theorem cycle_at {loop : Site} {t s : Option Thread} (cycle : Cycling loop t s) :
    ∃ e f, t = some (.inl e) ∧ s = some (.inl f) ∧ Cycling loop (some (.inl e)) (some (.inl f)) := by
  cases cycle with
  | call => exact ⟨_, _, rfl, rfl, .call⟩
  | write suffix => exact ⟨_, _, rfl, rfl, .write suffix⟩
  | discard suffix => exact ⟨_, _, rfl, rfl, .discard suffix⟩

private theorem cycle_progress {m : Model} {loops : Layout} {j : Nat} {loop : Site}
    {t : Sparse.State} {e : Source.Expr} {source : Thread}
    (tables : Tables m loops) (found : loops.at j = some loop)
    (permit : Permits loop.footprint t) (cycle : Cycling loop (some (.inl e)) (some source)) :
    Reducible (Scheduled.Step m.targetProgram) t e := by
  cases cycle with
  | call => exact ⟨_, _, dispatch (tables.target found) t⟩
  | @write op rest suffix =>
    have member := (tables.stores found op (suffix.subset (by simp))).1
    exact ⟨_, _, store (permit op.place member)⟩
  | discard _ => exact ⟨_, _, bind loop true _ t⟩

private theorem cycle_step {m : Model} {loops : Layout} {j : Nat} {loop : Site} {t s t' : Sparse.State}
    {e : Source.Expr} {source next : Thread} (tables : Tables m loops) (found : loops.at j = some loop)
    (pt : Permits loop.footprint t) (ps : Permits loop.footprint s)
    (cycle : Cycling loop (some (.inl e)) (some source))
    (actual : Scheduled.Step m.targetProgram t e next t') :
    ∃ eS nextS s', source = .inl eS ∧ Scheduled.Step m.sourceProgram s eS nextS s' ∧
      Cycling loop (some next) (some nextS) ∧ PeerEffect m.scalarRel loop.footprint t s t' s' := by
  cases cycle with
  | call =>
    obtain ⟨rfl, rfl⟩ := dispatch_inv (tables.target found) actual
    exact ⟨_, _, _, rfl, dispatch (tables.source found) s, .write (List.suffix_refl _), .idle⟩
  | @write op rest suffix =>
    obtain ⟨member, values⟩ := tables.stores found op (suffix.subset (by simp))
    obtain ⟨rfl, rfl⟩ := store_inv (pt op.place member) actual
    exact ⟨_, _, _, rfl, store (ps op.place member), .discard suffix,
      .store member values⟩
  | @discard op rest suffix =>
    obtain ⟨rfl, rfl⟩ := bind_inv actual
    have resumed : Cycling loop (some (.inl (loop.code true rest))) (some (.inl (loop.code false rest))) := by
      cases rest with
      | nil => exact .call
      | cons next tail => exact .write ((List.suffix_cons op (next :: tail)).trans suffix)
    exact ⟨_, _, _, rfl, bind loop false rest s, resumed, .idle⟩

theorem view_length (loops : Layout) (plans : Plans) (p : Pool) :
    (view loops plans p).threads.length = p.threads.length := by
  simp [view, park, Family.mask_length]

theorem view_lookup (loops : Layout) (plans : Plans) (p : Pool) (i : Nat) :
    (view loops plans p).threads[i]? = p.threads[i]?.map (fun thread =>
      if (Family.pendingAt (maskPlans plans) i).isSome then .inr (.val []) else hide loops i thread) := by
  simp only [view, park, Family.mask_lookup, List.getElem?_mapIdx, Option.map_map, Function.comp_def]

theorem view_main (loops : Layout) (plans : Plans) (p : Pool) :
    (view loops plans p).threads[0]? = p.threads[0]? := by
  rw [view_lookup]
  cases p.threads[0]? <;> rfl

theorem view_replace (loops : Layout) (plans : Plans) (p : Pool) (j : Nat)
    (next : Thread) (state : Sparse.State) (bound : j + 1 < p.threads.length) :
    view loops plans (p.replace (j + 1) next state) =
      (view loops plans p).replace (j + 1)
        (if (Family.pendingAt (maskPlans plans) (j + 1)).isSome then .inr (.val []) else hide loops (j + 1) next)
        state := by
  suffices same : (view loops plans (p.replace (j + 1) next state)).threads =
      ((view loops plans p).replace (j + 1) _ state).threads by
    exact congrArg (fun ts => (⟨ts, state⟩ : Pool)) same
  apply List.ext_getElem?
  intro i
  rw [view_lookup]
  simp only [Concurrent.Pool.replace]
  by_cases same : i = j + 1
  · subst i
    have masked : j + 1 < (view loops plans p).threads.length := view_length loops plans p ▸ bound
    rw [List.getElem?_set_self bound, List.getElem?_set_self masked]
    rfl
  · rw [List.getElem?_set_ne (Ne.symm same), List.getElem?_set_ne (Ne.symm same), view_lookup]

theorem active {loops : Layout} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {j : Nat} {loop : Site} (cycles : Loops loops fs plans t s) (found : loops.at j = some loop) :
    activeAt t (j + 1) ∧ activeAt s (j + 1) := by
  obtain ⟨e, f, atT, atS, _⟩ := cycle_at (cycles.atSlot found).2.2
  exact ⟨⟨e, atT⟩, ⟨f, atS⟩⟩

theorem progress {m : Model} {loops : Layout} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {j : Nat} {loop : Site} (tables : Tables m loops) (found : loops.at j = some loop)
    (cycles : Loops loops fs plans t s) (frames : Frames m.scalarRel fs (view loops plans t) (view loops plans s)) :
    ∃ next, Step m.targetProgram t (j + 1) [] next := by
  obtain ⟨place, _, cycle⟩ := cycles.atSlot found
  obtain ⟨e, _, atT, _, paired⟩ := cycle_at cycle
  obtain ⟨_, _, _, _, _, permit, _⟩ := frames.atPeer place
  obtain ⟨_, _, edge⟩ := cycle_progress tables found permit paired
  exact ⟨_, empty_step_iff.mpr (.run atT edge)⟩

theorem match_selected {m : Model} {framedRel : List Footprint → Pool → Pool → Prop}
    {loops : Layout} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {j : Nat} {loop : Site} {spawned : List Source.Expr}
    {programT programS : Program}
    (tables : Tables {m with targetProgram := programT, sourceProgram := programS} loops)
    (found : loops.at j = some loop)
    (transport : FrameTransport m framedRel) (policy : Policy m fs)
    (framed : framedRel fs (view loops plans t) (view loops plans s))
    (cycles : Loops loops fs plans t s) (actual : Step programT t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step programS s (j + 1) [] s' ∧
        framedRel fs (view loops plans t') (view loops plans s') ∧
        Loops loops fs plans t' s' ∧ KeepsOthers fs (j + 1) t s t' s' := by
  obtain ⟨place, ordinary, cycle⟩ := cycles.atSlot found
  obtain ⟨e, f, atT, atS, paired⟩ := cycle_at cycle
  obtain ⟨_, _, _, _, _, permitT, permitS⟩ := (transport.frames framed).atPeer place
  have empty := Finite.empty_of_ready atT (cycle_progress tables found permitT paired) actual
  subst spawned
  cases empty_step_iff.mp actual with
  | @run expr next state atActual edge =>
    cases Option.some.inj (atT.symm.trans atActual)
    obtain ⟨_, nextS, stateS, sourceEq, source, after, effect⟩ := cycle_step tables found permitT permitS paired edge
    cases Sum.inl.inj sourceEq
    have sourceEdge := empty_step_iff.mpr (.run atS source)
    have tBound := (List.getElem?_eq_some_iff.mp atT).1
    have sBound := (List.getElem?_eq_some_iff.mp atS).1
    have masked (thread : Thread) :
        (if (Family.pendingAt (maskPlans plans) (j + 1)).isSome then .inr (.val []) else hide loops (j + 1) thread) =
          .inr (.val []) := by
      simp [hide, found]
    obtain ⟨nextFrame, keeps⟩ := transport.effect policy framed place .done effect
    have nextFramed : framedRel fs (view loops plans (t.replace (j + 1) next state))
        (view loops plans (s.replace (j + 1) nextS stateS)) := by
      rw [view_replace _ _ _ _ _ _ tBound, view_replace _ _ _ _ _ _ sBound, masked, masked]
      exact nextFrame
    refine ⟨rfl, List.length_set, _, sourceEdge, nextFramed, ⟨?_⟩,
      ⟨fun _ ne => ⟨List.getElem?_set_ne ne.symm, List.getElem?_set_ne ne.symm⟩, keeps.2⟩⟩
    intro k other atLoop
    by_cases same : k = j
    · subst k
      cases Option.some.inj (found.symm.trans atLoop)
      refine ⟨place, ordinary, ?_⟩
      simpa only [Concurrent.Pool.replace, List.getElem?_set_self tBound, List.getElem?_set_self sBound] using after
    · obtain ⟨fp, noPlan, old⟩ := cycles.atSlot atLoop
      have apart : j + 1 ≠ k + 1 := fun eq => same (Nat.succ.inj eq.symm)
      exact ⟨fp, noPlan, by simpa only [Concurrent.Pool.replace, List.getElem?_set_ne apart] using old⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
