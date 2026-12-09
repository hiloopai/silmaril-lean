module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Rank
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Selection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Projection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Simulation
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Peer

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Tables view cycle_at)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model Slot)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter (physicalRank Observes)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (visible_at step_lift safe_project Visible)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair (match_ranked_steps_for)

private theorem caller_physical {phase : Slot → Slot → Prop} {loops : Layout} {plans : Spin.Tree.Plans}
    {t s : Pool} (before : Spin.Tree.Caller.At phase (view loops plans t) (view loops plans s)) :
    Spin.Tree.Caller.At phase t s := by
  obtain ⟨a, b, atT, atS, phase⟩ := before
  rw [view_main] at atT atS
  exact ⟨a, b, atT, atS, phase⟩

private theorem visible_or_loop (loops : Layout) (i : Nat) :
    Visible loops i ∨ ∃ j loop, i = j + 1 ∧ loops.at j = some loop := by
  cases i with
  | zero => exact .inl True.intro
  | succ j =>
    cases h : loops.at j with
    | none => exact .inl h
    | some loop => exact .inr ⟨j, loop, rfl, h⟩

theorem ranked_step {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop} {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (caller : Spin.Tree.Caller m phase admit) (move : CallerMoves m phase admit)
    (overwrite : CallerOverwrite m phase admit)
    (admitted : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, admit p)
    (tables : Tables m loops) (policy : Footprints m loops fs)
    (before : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (actual : Fork.Step m.targetProgram t i spawned t') :
    ∃ n fs' plans' s', Fork.Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Footprints m loops fs' ∧ Related m loops (Spin.Tree.CallerFrames m phase admit) fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans ∧
      (n = 0 → spawned = [] ∧ physicalRank t' i < physicalRank t i) := by
  cases i with
  | zero =>
    obtain ⟨rfl, n, s', source, position, length, rank, effect⟩ :=
      move (caller_physical before.tree.framed.caller) safe actual
    obtain ⟨next, lenT⟩ := after_caller policy admitted before actual source length position effect
    exact ⟨n, fs, plans, s', source, policy, next, congrArg (· + Spin.Tree.remaining plans) lenT,
      fun omitted => ⟨rfl, rank omitted⟩⟩
  | succ j =>
    cases h : loops.at j with
    | none =>
      let ops := Spin.Tree.caller_operations (site := none) caller True.intro
      obtain ⟨_, fs', plans', s', edge, newPolicy, after, _, budget⟩ :=
        match_noncyclic ops.transport policy before h actual
      exact ⟨1, fs', plans', s', .cons edge .refl, newPolicy, after, budget, nofun⟩
    | some loop =>
      obtain ⟨_, length, s', source, after, _⟩ :=
        match_cyclic tables h policy overwrite (admitted h) before actual
      exact ⟨1, fs, plans, s', .cons source .refl, policy, after,
        congrArg (· + Spin.Tree.remaining plans) length, nofun⟩

private theorem progress_for {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop} {t s : Pool} {i : Nat} {e : Source.Expr}
    (caller : Spin.Tree.Caller m phase admit) (tables : Tables m loops)
    (related : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (found : t.threads[i]? = some (.inl e)) :
    ∃ spawned next, Fork.Step m.targetProgram t i spawned next := by
  rcases visible_or_loop loops i with visible | ⟨j, loop, rfl, atLoop⟩
  · let ops := Spin.Tree.caller_operations (site := none) caller True.intro
    obtain ⟨spawned, _, projected⟩ := Spin.Tree.progress_in ops related.tree (safe_project related.sourceBound safe)
      ((visible_at visible).trans found)
    obtain ⟨next, edge, _⟩ := step_lift related.targetBound projected
    exact ⟨spawned, next, edge⟩
  · obtain ⟨_, _, next, edge⟩ := cyclic_progress tables atLoop related.cycles
    exact ⟨[], next, edge⟩

private theorem returns_for {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop} {t s : Pool} {i : Nat} {v : Source.Result}
    (caller : Spin.Tree.Caller m phase admit)
    (related : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w := by
  rcases visible_or_loop loops i with visible | ⟨j, loop, rfl, atLoop⟩
  · let ops := Spin.Tree.caller_operations (site := none) caller True.intro
    obtain ⟨w, atSource, observation⟩ := Spin.Tree.returns_in ops related.tree ((visible_at visible).trans found)
    exact ⟨w, (visible_at visible).symm.trans atSource, observation⟩
  · obtain ⟨_, _, cycle, _⟩ := related.cycles.atSlot atLoop
    obtain ⟨_, _, atT, _, _⟩ := cycle_at cycle
    rw [found] at atT
    cases atT

private theorem source_active {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop} {t s : Pool} {i : Nat}
    (caller : Spin.Tree.Caller m phase admit)
    (related : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (live : Fork.activeAt s i) : Fork.activeAt t i := by
  obtain ⟨e, atSource⟩ := live
  have lenT := related.tree.framed.peers.targetLength
  have lenS := related.tree.framed.peers.sourceLength
  change (view loops plans t).threads.length = _ at lenT
  change (view loops plans s).threads.length = _ at lenS
  rw [view_length] at lenT lenS
  have inTarget : i < t.threads.length := by
    have bound := (List.getElem?_eq_some_iff.mp atSource).1
    omega
  have atTarget : t.threads[i]? = some t.threads[i] := List.getElem?_eq_some_iff.mpr ⟨inTarget, rfl⟩
  generalize t.threads[i] = thread at atTarget
  cases thread with
  | inl e => exact ⟨e, atTarget⟩
  | inr v =>
    obtain ⟨_, done, _⟩ := returns_for caller related atTarget
    rw [atSource] at done
    cases done

theorem adequacy_for {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop} {t s : Pool}
    (caller : Spin.Tree.Caller m phase admit) (move : CallerMoves m phase admit)
    (overwrite : CallerOverwrite m phase admit)
    (admitted : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, admit p)
    (tables : Tables m loops) (policy : Footprints m loops fs)
    (related : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) :
    Adequacy m loops (Spin.Tree.CallerFrames m phase admit) plans t s := by
  let sim : Fork.Fair.RankedSimulation m.targetProgram m.sourceProgram :=
    { related := fun t' s' => ∃ fs' plans', Footprints m loops fs' ∧
        Related m loops (Spin.Tree.CallerFrames m phase admit) fs' plans' t' s' ∧
        t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans
      active := by
        rintro _ _ _ ⟨_, _, _, after, _⟩ live
        exact source_active caller after live
      step := by
        rintro _ _ _ _ _ ⟨_, _, current, after, budget⟩ reachable actual
        obtain ⟨n, fs', plans', s', source, policy', next, present, rank⟩ :=
          ranked_step caller move overwrite (fun found => admitted found) tables current after reachable actual
        exact ⟨n, s', source, ⟨fs', plans', policy', next, present.trans budget⟩, rank⟩ }
  have initial : sim.related t s := ⟨fs, plans, policy, related, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ trace _ _ found
    obtain ⟨_, _, _, source, ⟨_, _, _, after, _⟩, _, _⟩ := match_ranked_steps_for sim initial safe trace
    exact progress_for caller tables after (Fork.Finite.reachable_safe safe source) found
  · intro _ _ trace
    obtain ⟨matched, s', aligned, source, ⟨fs', plans', policy', after, budget⟩, _, _⟩ :=
      match_ranked_steps_for sim initial safe trace
    exact ⟨matched, fs', plans', s', aligned, source, policy', after, budget, returns_for caller after⟩
  · intro target fair
    obtain ⟨source, sourceFair, index, start, boundaries, rounds⟩ :=
      Fork.Fair.match_rounds_for sim initial safe target fair
    have covers (k : Nat) : k ≤ index k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        obtain ⟨count, positive, endIndex, _⟩ := rounds k
        omega
    refine ⟨source, sourceFair, index, start, boundaries, rounds, ?_⟩
    intro k i v returned
    obtain ⟨_, _, _, after, _⟩ := boundaries k
    exact returns_for caller after (Spin.Tree.round_return target (covers k) returned)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
