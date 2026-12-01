module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Projection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Selection

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes physicalRank)

private theorem park_hidden_replace {loops : Layout} {p : Pool} {j : Nat} {loop : Site}
    (found : loops.at j = some loop) (bound : j + 1 < p.threads.length) (next : Thread) (state : Sparse.State) :
    park loops (p.replace (j + 1) next state) = ⟨(park loops p).threads, state⟩ := by
  suffices same : (park loops (p.replace (j + 1) next state)).threads = (park loops p).threads by
    exact congrArg (fun ts => (⟨ts, state⟩ : Pool)) same
  apply List.ext_getElem?
  intro i
  rw [park_lookup, park_lookup]
  by_cases selected : i = j + 1
  · subst i
    have existsThread := List.getElem?_eq_some_iff.mpr ⟨bound, rfl⟩
    rw [Concurrent.Pool.replace, List.getElem?_set_self bound, existsThread]
    simp [hide, found]
  · rw [Concurrent.Pool.replace, List.getElem?_set_ne (Ne.symm selected)]

private theorem hidden_step {loops : Layout} {program : OpenCall.Program} {p q : Pool}
    {j : Nat} {loop : Site} (found : loops.at j = some loop) (edge : Step program p (j + 1) [] q) :
    (park loops q).threads = (park loops p).threads := by
  cases empty_step_iff.mp edge with
  | run atSlot _ =>
    rw [park_hidden_replace found (List.getElem?_eq_some_iff.mp atSlot).1]

private theorem loop_match {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {j : Nat} {loop : Site} {spawned : List Source.Expr}
    (ops : Spin.Tree.OperationsFor m none framedRel) (tables : Tables m loops)
    (policy : Policy m fs)
    (rel : Related m loops framedRel fs plans t s) (found : loops.at j = some loop)
    (actual : Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step m.sourceProgram s (j + 1) [] s' ∧
        Related m loops framedRel fs plans t' s' := by
  obtain ⟨rfl, length, s', stepS, after, cycles, keeps⟩ :=
    match_selected tables found ops.transport policy rel.tree.framed rel.loopsAt actual
  have unchangedT := hidden_step found actual
  have unchangedS := hidden_step found stepS
  refine ⟨rfl, length, s', stepS, bound_step rel.targetBound actual, bound_step rel.sourceBound stepS,
    ⟨rel.tree.length, after, True.intro, True.intro, True.intro, ?_⟩, cycles⟩
  · intro k plan pending
    have apart : k + 1 ≠ j + 1 := by
      intro eq
      rw [Nat.succ.inj eq, (rel.loopsAt.atSlot found).2.1] at pending
      cases pending
    have cert := rel.tree.atPending pending
    refine ⟨⟨cert.certified, cert.footprint, ?_⟩, ?_⟩
    · rw [unchangedT, unchangedS]
      exact cert.code
    · intro p member
      obtain ⟨keepsT, keepsS⟩ := keeps.2 cert.footprint apart member
      simpa only [PublicAt, park, keepsT.heap, keepsS.heap] using cert.publicByte p member

private theorem tree_match {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (ops : Spin.Tree.OperationsFor m none framedRel) (policy : Policy m fs)
    (rel : Related m loops framedRel fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) (visible : Visible loops i)
    (actual : Step m.targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m loops framedRel fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) := by
  obtain ⟨n, fs', plans', projected, run, policy', after, budget, rank, metadata⟩ :=
    Spin.Tree.ranked_match_step_in ops policy rel.tree (safe_project rel.sourceBound safe)
      (step_project rel.targetBound visible actual)
  obtain ⟨s', trace, rfl⟩ := steps_lift rel.sourceBound run
  refine ⟨n, fs', plans', s', trace, policy',
    ⟨bound_step rel.targetBound actual, steps_bound rel.sourceBound trace, after, ⟨?_⟩⟩,
    by simpa only [park_length] using budget, ?_⟩
  · intro j loop found
    obtain ⟨fp, ordinary, cycle⟩ := rel.loopsAt.atSlot found
    have apart : j + 1 ≠ i := by
      rintro rfl
      have impossible : loops.at j = none := visible
      rw [found] at impossible
      cases impossible
    obtain ⟨e, f, atT, atS, _⟩ := cycle_at cycle
    have targetLookup := Fair.steps_other (.cons actual .refl) (List.getElem?_eq_some_iff.mp atT).1
      (fun member => apart (List.mem_singleton.mp member))
    have sourceLookup := Fair.steps_other trace (List.getElem?_eq_some_iff.mp atS).1
      (fun member => apart (List.eq_of_mem_replicate member))
    obtain ⟨fp', plan'⟩ := metadata apart (List.getElem?_eq_some_iff.mp fp).1
    exact ⟨fp'.trans fp, plan'.trans ordinary, by rwa [targetLookup, sourceLookup]⟩
  · intro zero
    obtain ⟨caller, empty, smaller⟩ := rank zero
    exact ⟨caller, empty, by simpa only [physicalRank, visible_at visible] using smaller⟩

private theorem visible_or_loop (loops : Layout) (i : Nat) :
    Visible loops i ∨ ∃ j loop, i = j + 1 ∧ loops.at j = some loop := by
  cases i with
  | zero => exact .inl True.intro
  | succ j =>
    cases h : loops.at j with
    | none => exact .inl h
    | some loop => exact .inr ⟨j, loop, rfl, h⟩

theorem ranked_match_step {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (ops : Spin.Tree.OperationsFor m none framedRel) (tables : Tables m loops)
    (policy : Policy m fs)
    (rel : Related m loops framedRel fs plans t s)
    (safe : Finite.Safe m.sourceProgram s)
    (actual : Step m.targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m loops framedRel fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) := by
  rcases visible_or_loop loops i with visible | ⟨j, loop, rfl, found⟩
  · exact tree_match ops policy rel safe visible actual
  · obtain ⟨_, length, s', stepS, related⟩ := loop_match ops tables policy rel found actual
    exact ⟨1, fs, plans, s', .cons stepS .refl, policy, related,
      congrArg (· + Spin.Tree.remaining plans) length, nofun⟩

theorem progress_for {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (ops : Spin.Tree.OperationsFor m none framedRel)
    (tables : Tables m loops)
    (rel : Related m loops framedRel fs plans t s) (safe : Finite.Safe m.sourceProgram s)
    (found : t.threads[i]? = some (.inl e)) :
    ∃ spawned next, Step m.targetProgram t i spawned next := by
  rcases visible_or_loop loops i with visible | ⟨j, loop, rfl, atLoop⟩
  · obtain ⟨spawned, _, projected⟩ := Spin.Tree.progress_in ops rel.tree (safe_project rel.sourceBound safe)
      ((visible_at visible).trans found)
    obtain ⟨next, edge, _⟩ := step_lift rel.targetBound projected
    exact ⟨spawned, next, edge⟩
  · obtain ⟨next, edge⟩ := progress tables atLoop rel.loopsAt (ops.transport.frames rel.tree.framed)
    exact ⟨[], next, edge⟩

theorem returns_for {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} {i : Nat} {v : Source.Result} (ops : Spin.Tree.OperationsFor m none framedRel)
    (rel : Related m loops framedRel fs plans t s) (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes m i t v s w := by
  rcases visible_or_loop loops i with visible | ⟨j, loop, rfl, atLoop⟩
  · obtain ⟨w, atSource, observation⟩ := Spin.Tree.returns_in ops rel.tree ((visible_at visible).trans found)
    exact ⟨w, (visible_at visible).symm.trans atSource, observation⟩
  · obtain ⟨_, live⟩ := (active rel.loopsAt atLoop).1
    rw [found] at live
    cases live

private theorem source_active {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} {i : Nat} (ops : Spin.Tree.OperationsFor m none framedRel)
    (rel : Related m loops framedRel fs plans t s) (live : activeAt s i) : activeAt t i := by
  obtain ⟨e, atSource⟩ := live
  have frames := ops.transport.frames rel.tree.framed
  have lenT := frames.targetLength
  have lenS := frames.sourceLength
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
    obtain ⟨_, done, _⟩ := returns_for ops rel atTarget
    rw [atSource] at done
    cases done

private theorem match_steps {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {schedule : List Nat} (ops : Spin.Tree.OperationsFor m none framedRel)
    (tables : Tables m loops)
    (policy : Policy m fs) (rel : Related m loops framedRel fs plans t s)
    (safe : Finite.Safe m.sourceProgram s)
    (run : Finite.Steps m.targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps m.sourceProgram s matched s' ∧
      Policy m fs' ∧ Related m loops framedRel fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans := by
  induction run generalizing fs plans s with
  | refl => exact ⟨[], fs, plans, s, .nil, .refl, policy, rel, rfl⟩
  | cons head _ ih =>
    obtain ⟨n, _, _, _, first, policy', rel', budget, _⟩ :=
      ranked_match_step ops tables policy rel safe head
    obtain ⟨_, fs', plans', s', aligned, rest, finalPolicy, after, bound⟩ :=
      ih policy' rel' (Finite.reachable_safe safe first)
    exact ⟨_, fs', plans', s', .cons n aligned, Finite.append first rest, finalPolicy, after, bound.trans budget⟩

theorem adequacy_for {m : Model} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} (ops : Spin.Tree.OperationsFor m none framedRel) (tables : Tables m loops)
    (policy : Policy m fs)
    (rel : Related m loops framedRel fs plans t s) (safe : Finite.Safe m.sourceProgram s) :
    Adequacy m loops framedRel plans t s := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ trace _ _ found
    obtain ⟨_, _, _, _, _, matched, _, after, _⟩ := match_steps ops tables policy rel safe trace
    exact progress_for ops tables after (Finite.reachable_safe safe matched) found
  · intro _ _ trace
    obtain ⟨_, _, _, _, aligned, matched, policy', after, budget⟩ :=
      match_steps ops tables policy rel safe trace
    exact ⟨_, _, _, _, aligned, matched, policy', after, budget, returns_for ops after⟩
  · intro target fair
    let sim : Fair.RankedSimulation m.targetProgram m.sourceProgram :=
      { related := fun t' s' => ∃ fs' plans', Policy m fs' ∧ Related m loops framedRel fs' plans' t' s' ∧
          t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans
        active := by
          rintro _ _ _ ⟨_, _, _, after, _⟩ live
          exact source_active ops after live
        step := by
          rintro _ _ _ _ _ ⟨_, _, policy', after, budget⟩ actualSafe actual
          obtain ⟨n, fs', plans', s', edge, nextPolicy, next, kept, rank⟩ :=
            ranked_match_step ops tables policy' after actualSafe actual
          exact ⟨n, s', edge, ⟨fs', plans', nextPolicy, next, kept.trans budget⟩, fun omitted => (rank omitted).2⟩ }
    obtain ⟨source, sourceFair, index, start, boundaries, rounds⟩ :=
      Fair.match_rounds_for sim ⟨fs, plans, policy, rel, rfl⟩ safe target fair
    have covers (k : Nat) : k ≤ index k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        obtain ⟨count, positive, endIndex, _⟩ := rounds k
        omega
    refine ⟨source, sourceFair, index, start, boundaries, rounds, ?_⟩
    intro k i v returned
    obtain ⟨_, _, _, after, _⟩ := boundaries k
    exact returns_for ops after
      (Spin.Tree.round_return target (covers k) returned)

theorem initial_related {m : Model} {loops : Layout} {phase : PhaseScheduler.Slot → PhaseScheduler.Slot → Prop}
    {admit : Sparse.Place → Prop} {heapView : HeapletView} {owners : CallMap}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (peers : Spin.Tree.InitialPeersFor m.scalarRel none fs plans (park loops t) (park loops s))
    (cycles : Loops loops fs plans t s) (boundT : loops.length + 1 ≤ t.threads.length)
    (boundS : loops.length + 1 ≤ s.threads.length)
    (caller : Spin.Tree.Caller.At phase t s) (sites : Spin.Tree.AdmittedSites admit fs)
    (heaps : StateRel m.scalarRel heapView owners t.state s.state)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      ¬ heapView.privateAt owners p.location) :
    Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s := by
  have atPark : Spin.Tree.Caller.At phase (park loops t) (park loops s) := by
    unfold Spin.Tree.Caller.At
    rw [visible_at (loops := loops) (p := t) (i := 0) True.intro,
      visible_at (loops := loops) (p := s) (i := 0) True.intro]
    exact caller
  refine ⟨boundT, boundS, Spin.Tree.assemble_initial peers atPark sites ?_, cycles⟩
  intro j fp p found member value byte
  change t.state.heap p.location = some value at byte
  have initialByte := heaps.heap p.location (by rw [byte]; rfl)
  exact (initialByte.resolve_right (publicPeers found member)) value byte

theorem caller_adequacy {m : Model} {loops : Layout} {phase : PhaseScheduler.Slot → PhaseScheduler.Slot → Prop}
    {admit : Sparse.Place → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (caller : Spin.Tree.Caller m phase admit) (tables : Tables m loops) (policy : Policy m fs)
    (related : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) :
    Adequacy m loops (Spin.Tree.CallerFrames m phase admit) plans t s :=
  adequacy_for (Spin.Tree.caller_operations (site := none) caller True.intro) tables policy related safe

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
