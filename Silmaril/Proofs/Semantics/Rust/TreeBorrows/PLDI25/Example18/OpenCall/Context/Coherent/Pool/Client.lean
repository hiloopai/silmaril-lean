module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Client

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (Program Function callExpr seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context (World allocation_step)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
  (installNested answer observes_answer nested_coherent_witness peer_lookup)
open Concurrent (PoolStep PoolSteps PoolSafe FairDiverges ScheduledRun)

@[expose] def call : Source.Expr := callExpr "spinPeer" (.val [])
private def delay : Source.Expr := seq (.val []) call
private def peerBody (target : Bool) : Source.Expr := if target then delay else call
private def peerFn (target : Bool) : Function := ⟨"unused", peerBody target⟩
private def ambient (target : Bool) : Program
  | "spinPeer" => some (peerFn target)
  | _ => none

def program (target : Bool) : Program := installNested (ambient target) target

private theorem peer_apply (target : Bool) : (peerFn target).apply (.val []) = peerBody target := by
  cases target <;> simp [peerFn, peerBody, delay, call, seq, callExpr, Function.apply, Result.toExpr,
    Expr.subst.eq_2, Expr.subst.eq_13, Expr.subst.eq_17]

private theorem dispatch (target : Bool) (s : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head (program target)) call s (peerBody target) s [] := by
  have found : program target "spinPeer" = some (peerFn target) := peer_lookup (ambient target) target
  have step := call_edge found (.val []) s
  rwa [peer_apply] at step

private theorem discard (s : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head (program true)) delay s call s [] :=
  bind_edge none (.val []) call s

private def peerRel (r : Nat) (t s : Config) : Prop :=
  s.1 = call ∧ ((t.1 = call ∧ r = 0) ∨ (t.1 = delay ∧ r = 1))

private theorem peer_advance {r : Nat} {t s next : Config} (held : peerRel r t s)
    (step : Edge (program true) t next) :
    ∃ n rank back, Trace (program false) n s back ∧ (n = 0 → rank < r) ∧ peerRel rank next back ∧
      next.2 = t.2 ∧ back.2 = s.2 := by
  rcases held with ⟨atS, ⟨atT, rfl⟩ | ⟨atT, rfl⟩⟩
  · have edge : Source.PrimStep (Entry.Allocation.Head (program true)) t.1 t.2 delay t.2 [] := by
      rw [atT]
      exact dispatch true t.2
    have eq : (delay, t.2) = next := Entry.Scheduled.primitive_unique edge step
    have back : Trace (program false) 1 s (call, s.2) := by
      change Source.Steps (Entry.Scheduled.Head (program false)) 1 s.1 s.2 call s.2
      rw [atS]
      exact ⟨call, s.2, allocation_step (dispatch false s.2), rfl, rfl⟩
    rw [← eq]
    exact ⟨1, 1, (call, s.2), back, nofun, ⟨rfl, .inr ⟨rfl, rfl⟩⟩, rfl, rfl⟩
  · have edge : Source.PrimStep (Entry.Allocation.Head (program true)) t.1 t.2 call t.2 [] := by
      rw [atT]
      exact discard t.2
    have eq : (call, t.2) = next := Entry.Scheduled.primitive_unique edge step
    rw [← eq]
    exact ⟨0, 0, s, ⟨rfl, rfl⟩, fun _ => Nat.zero_lt_succ _, ⟨atS, .inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩

private theorem never_return {r : Nat} {t s : Config} {v : Source.Result}
    (held : peerRel r t s) (ready : t.1.toResult = some v) : False := by
  rcases held.2 with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at ready <;> cases ready

def peer : Component (program true) (program false) Eq where
  world := fun _ _ => True
  sim := {
    related := peerRel
    state := fun _ => trivial
    finish := fun held ready => (never_return held ready).elim
    ready := by
      intro _ t _ held _
      rcases held.2 with ⟨eq, _⟩ | ⟨eq, _⟩
      · exact ⟨(delay, t.2), allocation_step (eq.symm ▸ dispatch true t.2)⟩
      · exact ⟨(call, t.2), allocation_step (eq.symm ▸ discard t.2)⟩
    advance := by
      intro _ _ _ _ held step
      obtain ⟨n, rank, back, trace, smaller, later, _, _⟩ := peer_advance held step
      exact ⟨n, rank, back, trace, smaller, later⟩ }
  effect t s t' s' := t' = t ∧ s' = s
  advance := peer_advance
  finish := fun held ready => (never_return held ready).elim

theorem peer_seed (t s : Sparse.State) :
    SlotRelated peer 0 (.inl call) (.inl call) t s :=
  .inl ⟨call, call, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

theorem loop_compatible : Compatible (fun _ => peer) := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ effect held
    obtain ⟨rfl, rfl⟩ := effect
    exact held
  · intros
    trivial

/-- Two actual target reductions of the installed recursive peer. The
second is the administrative stutter matched by zero source steps. -/
theorem target_cycle (s : Sparse.State) : Trace (program true) 2 (call, s) (call, s) :=
  ⟨delay, s, allocation_step (dispatch true s), call, s, allocation_step (discard s), rfl, rfl⟩

private def components (main : Component (program true) (program false) Eq) : Nat → Component (program true) (program false) Eq
  | 0 => main
  | _ + 1 => peer

private theorem compatible {world : World}
    (main : Simulation (program true) (program false) world Eq) :
    Compatible (components (.unrestricted main)) := by
  constructor
  · intro i j r a b t s t' s' different effect related
    cases i with
    | zero =>
      cases j with
      | zero => exact (different rfl).elim
      | succ _ => exact related
    | succ _ =>
      obtain ⟨rfl, rfl⟩ := effect
      exact related
  · intro i j t s t' s' different effect held
    cases i with
    | zero =>
      cases j with
      | zero => exact (different rfl).elim
      | succ _ => exact trivial
    | succ _ =>
      obtain ⟨rfl, rfl⟩ := effect
      exact held

private def two (main : Thread) (e : Source.Expr) (s : Sparse.State) : Example18.Pool :=
  ⟨[main, .inl e], s⟩

def initial : Example18.Pool := two (asThread EmptyMain.startExpr) call Sparse.empty

private theorem initial_related :
    ∃ slots : Nat → Component (program true) (program false) Eq, ∃ ranks,
      Compatible slots ∧ Related slots ranks initial initial := by
  obtain ⟨rank, sim, seed⟩ := nested_coherent_witness (ambient true) (ambient false)
  let ranks : Nat → Nat
    | 0 => rank
    | _ + 1 => 0
  refine ⟨components (.unrestricted sim), ranks, compatible sim, rfl, ?_⟩
  intro i a b atT atS
  cases i with
  | zero =>
    have atA : asThread EmptyMain.startExpr = a := Option.some.inj atT
    have atB : asThread EmptyMain.startExpr = b := Option.some.inj atS
    exact .inl ⟨_, _, atA.symm, atB.symm, seed⟩
  | succ i =>
    cases i with
    | zero =>
      have atA : (.inl call : Thread) = a := Option.some.inj atT
      have atB : (.inl call : Thread) = b := Option.some.inj atS
      exact .inl ⟨call, call, atA.symm, atB.symm, rfl, .inl ⟨rfl, rfl⟩⟩
    | succ i => simp [initial, two] at atT

theorem mixed_adequacy :
    (FairDiverges (Entry.Scheduled.Step (program true)) initial →
      FairDiverges (Entry.Scheduled.Step (program false)) initial) ∧
    (∀ {schedule : List Nat} {last : Example18.Pool} {v : Source.Result},
      PoolSteps (Entry.Scheduled.Step (program true)) initial schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ js last', PoolSteps (Entry.Scheduled.Step (program false)) initial js last' ∧
        last'.threads[0]? = some (.inr v)) ∧
    PoolSafe (Entry.Scheduled.Step (program true)) initial := by
  obtain ⟨_, _, policy, held⟩ := initial_related
  obtain ⟨fair, returns, safe⟩ := adequacy policy held
  refine ⟨fair, ?_, safe⟩
  intro _ _ _ run result
  obtain ⟨js, last, _, matched, observed, rfl⟩ := returns run result
  exact ⟨js, last, matched, observed⟩

private theorem peer_dispatch (main : Thread) (s : Sparse.State) :
    PoolStep (Entry.Scheduled.Step (program true)) (two main call s) 1 (two main delay s) :=
  .run rfl ⟨delay, allocation_step (dispatch true s), rfl⟩

private theorem peer_discard (main : Thread) (s : Sparse.State) :
    PoolStep (Entry.Scheduled.Step (program true)) (two main delay s) 1 (two main call s) :=
  .run rfl ⟨call, allocation_step (discard s), rfl⟩

private theorem first_round {n : Nat} {main : Thread} {s t : Sparse.State}
    (localRun : Concurrent.LocalSteps (Entry.Scheduled.Step (program true)) n main s (.inr answer) t)
    (positive : n ≠ 0) :
    ∃ remaining, PoolSteps (Entry.Scheduled.Step (program true)) (two main call s)
      (1 :: 0 :: 1 :: List.replicate remaining 0) (two (.inr answer) call t) := by
  cases localRun with
  | refl => exact (positive rfl).elim
  | cons first rest =>
    have tail := rest.toPool (pool := two _ call _) (i := 0) rfl
    exact ⟨_, .cons (peer_dispatch _ _) (.cons (.run rfl first) (.cons (peer_discard _ _) tail))⟩

private theorem mixed_target :
    ∃ run : ScheduledRun (Entry.Scheduled.Step (program true)) initial, run.Fair ∧
      (∃ remaining, run.schedule 0 = 1 :: 0 :: 1 :: List.replicate remaining 0) ∧
      (run.pool 1).threads[0]? = some (.inr answer) ∧ (run.pool 1).Active 1 := by
  obtain ⟨schedule, _, last, _, run, _, observed, _⟩ := observes_answer (ambient true) (ambient false)
  have nonempty : schedule.length ≠ 0 := by
    intro zero
    have empty : schedule = [] := List.length_eq_zero_iff.mp zero
    subst schedule
    cases run
    have impossible : some (asThread EmptyMain.startExpr) = some (.inr answer) := observed
    cases impossible
  obtain ⟨out, trace, shape, _⟩ := EmptyMain.singleton_project (e := EmptyMain.startExpr) run rfl
  rw [shape] at observed
  have result : asThread out = .inr answer := Option.some.inj observed
  have localRun := EmptyMain.local_replay trace
  rw [result] at localRun
  obtain ⟨remaining, first⟩ := first_round localRun nonempty
  let point : Nat → Example18.Pool
    | 0 => initial
    | _ + 1 => two (.inr answer) call last.state
  let selections : Nat → List Nat
    | 0 => 1 :: 0 :: 1 :: List.replicate remaining 0
    | _ + 1 => [1, 1]
  have steps (n : Nat) :
      PoolSteps (Entry.Scheduled.Step (program true)) (point n) (selections n) (point (n + 1)) := by
    cases n with
    | zero => exact first
    | succ n => exact .cons (peer_dispatch _ _) (.cons (peer_discard _ _) .refl)
  let scheduled : ScheduledRun (Entry.Scheduled.Step (program true)) initial :=
    ⟨point, selections, rfl, steps, fun n => by cases n <;> nofun⟩
  refine ⟨scheduled, ?_, ⟨remaining, rfl⟩, rfl, ⟨call, rfl⟩⟩
  intro n i ⟨e, atSlot⟩
  cases n with
  | zero =>
    cases i with
    | zero => exact List.mem_cons_of_mem _ List.mem_cons_self
    | succ i =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ i => simp [scheduled, point, initial, two] at atSlot
  | succ n =>
    cases i with
    | zero => cases atSlot
    | succ i =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ i => simp [scheduled, point, two] at atSlot

/-- A real two-slot fair run reaches main's result with the cyclic peer
still active. The same adequacy proof supplies source fairness and a
physical source observation at main. -/
theorem interleaved_client :
    ∃ run : ScheduledRun (Entry.Scheduled.Step (program true)) initial, run.Fair ∧
      (∃ remaining, run.schedule 0 = 1 :: 0 :: 1 :: List.replicate remaining 0) ∧
      (run.pool 1).threads[0]? = some (.inr (.val [.integer 42])) ∧ (run.pool 1).Active 1 ∧
      FairDiverges (Entry.Scheduled.Step (program false)) initial ∧
      ∃ schedule last, PoolSteps (Entry.Scheduled.Step (program false)) initial schedule last ∧
        last.threads[0]? = some (.inr (.val [.integer 42])) := by
  obtain ⟨run, fair, order, observed, live⟩ := mixed_target
  have first : PoolSteps (Entry.Scheduled.Step (program true)) initial (run.schedule 0) (run.pool 1) :=
    Eq.mp (congrArg (fun start => PoolSteps (Entry.Scheduled.Step (program true)) start
      (run.schedule 0) (run.pool 1)) run.start) (run.steps 0)
  exact ⟨run, fair, order, observed, live, mixed_adequacy.1 ⟨run, fair⟩, mixed_adequacy.2.1 first observed⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Client
