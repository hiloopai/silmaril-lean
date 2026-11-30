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
open Spin.Entry (installed)

private theorem from_primary {site : Spin.Site} {t s : Option Thread} (cycle : Spin.Cycling site t s) :
    Cycling (primarySite site) t s := by
  cases cycle
  · exact .call
  · exact .write
  · exact .discard

private theorem to_primary {site : Spin.Site} {t s : Option Thread} (cycle : Cycling (primarySite site) t s) :
    Spin.Cycling site t s := by
  cases cycle
  · exact .call
  · exact .write
  · exact .discard

private theorem combined_tables {m : Model} {loops : Layout} {primary : Spin.Site}
    (first : Spin.Tables (installed m primary) primary) (others : Tables (installed m primary) loops) :
    Tables (installed m primary) (loops.withPrimary primary) := by
  have decideSlot {j loop} (found : (loops.withPrimary primary).at j = some loop) :
      loop = primarySite primary ∨ loops.at j = some loop := by
    rw [withPrimary_at] at found
    split at found
    · exact .inl (Option.some.inj found).symm
    · exact .inr found
  exact ⟨fun found => (decideSlot found).elim (fun eq => eq ▸ first.target) others.target,
    fun found => (decideSlot found).elim (fun eq => eq ▸ first.source) others.source,
    fun found => (decideSlot found).elim (fun eq => eq ▸ first.values) others.values⟩

private theorem combined_cycles {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (separate : loops.at primary.peer = none) (rel : Related m primary loops framedRel fs plans t s) :
    Loops (loops.withPrimary primary) fs plans t s := by
  constructor
  intro j loop found
  rw [withPrimary_at] at found
  by_cases selected : j = primary.peer
  · subst j
    rw [ite_eq_left rfl] at found
    cases Option.some.inj found
    have visible : Visible loops (primary.peer + 1) := separate
    have cycle := rel.tree.loop
    rw [visible_at visible, visible_at visible] at cycle
    exact ⟨rel.tree.loopPlace, rel.tree.loopOrdinary, from_primary cycle⟩
  · exact rel.loopsAt.atSlot (by simpa [selected] using found)

theorem primary_active {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (separate : loops.at primary.peer = none) (rel : Related m primary loops framedRel fs plans t s) :
    activeAt t (primary.peer + 1) ∧ activeAt s (primary.peer + 1) :=
  active (combined_cycles separate rel) (by rw [withPrimary_at, ite_eq_left rfl])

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

private theorem primary_visible {primary : Spin.Site} {loops : Layout} {j : Nat} {loop : Site}
    (separate : loops.at primary.peer = none) (found : loops.at j = some loop) : j ≠ primary.peer := by
  rintro rfl
  rw [separate] at found
  cases found

private theorem loop_match {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {j : Nat} {loop : Site} {spawned : List Source.Expr}
    (ops : Spin.Tree.Operations m primary framedRel) (tables : Tables (installed m primary) loops)
    (separate : loops.at primary.peer = none) (policy : Policy m fs)
    (rel : Related m primary loops framedRel fs plans t s) (found : loops.at j = some loop)
    (actual : Step (installed m primary).targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Step (installed m primary).sourceProgram s (j + 1) [] s' ∧
        Related m primary loops framedRel fs plans t' s' := by
  have atCombined : (loops.withPrimary primary).at j = some loop := by
    rw [withPrimary_at, ite_eq_right (primary_visible separate found)]
    exact found
  have framed := rel.tree.framed
  rw [view_primary, view_primary] at framed
  obtain ⟨rfl, length, s', stepS, after, cycles, keeps⟩ :=
    match_selected (combined_tables ops.loopTables tables) atCombined ops.transport policy framed
      (combined_cycles separate rel) actual
  rw [← view_primary, ← view_primary] at after
  have unchangedT := hidden_step found actual
  have unchangedS := hidden_step found stepS
  have mainLoop : (loops.withPrimary primary).at primary.peer = some (primarySite primary) := by
    rw [withPrimary_at, ite_eq_left rfl]
  have primaryCycle := to_primary (cycles.atSlot mainLoop).2.2
  have visible : Visible loops (primary.peer + 1) := separate
  refine ⟨rfl, length, s', stepS, bound_step rel.targetBound actual, bound_step rel.sourceBound stepS,
    ⟨rel.tree.length, after, rel.tree.loopPlace, rel.tree.loopOrdinary, ?_, ?_⟩, ⟨?_⟩⟩
  · rwa [visible_at visible, visible_at visible]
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
  · intro k other atExtra
    have same : (loops.withPrimary primary).at k = some other := by
      rw [withPrimary_at, ite_eq_right (primary_visible separate atExtra)]
      exact atExtra
    exact cycles.atSlot same

private theorem tree_match {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (ops : Spin.Tree.Operations m primary framedRel) (policy : Policy m fs)
    (rel : Related m primary loops framedRel fs plans t s)
    (safe : Finite.Safe (installed m primary).sourceProgram s) (visible : Visible loops i)
    (actual : Step (installed m primary).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m primary).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m primary loops framedRel fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) := by
  obtain ⟨n, fs', plans', projected, run, policy', after, budget, rank, metadata⟩ :=
    Spin.Tree.ranked_match_step_for_keeps ops policy rel.tree (safe_project rel.sourceBound safe)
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

theorem ranked_match_step {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (ops : Spin.Tree.Operations m primary framedRel) (tables : Tables (installed m primary) loops)
    (separate : loops.at primary.peer = none) (policy : Policy m fs)
    (rel : Related m primary loops framedRel fs plans t s)
    (safe : Finite.Safe (installed m primary).sourceProgram s)
    (actual : Step (installed m primary).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m primary).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m primary loops framedRel fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) := by
  rcases visible_or_loop loops i with visible | ⟨j, loop, rfl, found⟩
  · exact tree_match ops policy rel safe visible actual
  · obtain ⟨_, length, s', stepS, related⟩ := loop_match ops tables separate policy rel found actual
    exact ⟨1, fs, plans, s', .cons stepS .refl, policy, related,
      congrArg (· + Spin.Tree.remaining plans) length, nofun⟩

theorem progress_for {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (ops : Spin.Tree.Operations m primary framedRel)
    (tables : Tables (installed m primary) loops) (separate : loops.at primary.peer = none)
    (rel : Related m primary loops framedRel fs plans t s) (safe : Finite.Safe (installed m primary).sourceProgram s)
    (found : t.threads[i]? = some (.inl e)) :
    ∃ spawned next, Step (installed m primary).targetProgram t i spawned next := by
  rcases visible_or_loop loops i with visible | ⟨j, loop, rfl, atLoop⟩
  · obtain ⟨spawned, _, projected⟩ := Spin.Tree.progress_for ops rel.tree (safe_project rel.sourceBound safe)
      ((visible_at visible).trans found)
    obtain ⟨next, edge, _⟩ := step_lift rel.targetBound projected
    exact ⟨spawned, next, edge⟩
  · have atCombined : (loops.withPrimary primary).at j = some loop := by
      rw [withPrimary_at, ite_eq_right (primary_visible separate atLoop)]
      exact atLoop
    have frames := ops.transport.frames rel.tree.framed
    rw [view_primary, view_primary] at frames
    obtain ⟨next, edge⟩ := progress (combined_tables ops.loopTables tables) atCombined
      (combined_cycles separate rel) frames
    exact ⟨[], next, edge⟩

theorem returns_for {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} {i : Nat} {v : Source.Result} (ops : Spin.Tree.Operations m primary framedRel)
    (rel : Related m primary loops framedRel fs plans t s) (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes (installed m primary) i t v s w := by
  rcases visible_or_loop loops i with visible | ⟨j, loop, rfl, atLoop⟩
  · obtain ⟨w, atSource, observation⟩ := Spin.Tree.returns_for ops rel.tree ((visible_at visible).trans found)
    exact ⟨w, (visible_at visible).symm.trans atSource, observation⟩
  · obtain ⟨_, live⟩ := (active rel.loopsAt atLoop).1
    rw [found] at live
    cases live

private theorem source_active {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} {i : Nat} (ops : Spin.Tree.Operations m primary framedRel)
    (rel : Related m primary loops framedRel fs plans t s) (live : activeAt s i) : activeAt t i := by
  obtain ⟨e, atSource⟩ := live
  have frames := ops.transport.frames rel.tree.framed
  have lenT := frames.targetLength
  have lenS := frames.sourceLength
  rw [view_primary, view_length] at lenT lenS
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

private theorem match_steps {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {schedule : List Nat} (ops : Spin.Tree.Operations m primary framedRel)
    (tables : Tables (installed m primary) loops) (separate : loops.at primary.peer = none)
    (policy : Policy m fs) (rel : Related m primary loops framedRel fs plans t s)
    (safe : Finite.Safe (installed m primary).sourceProgram s)
    (run : Finite.Steps (installed m primary).targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps (installed m primary).sourceProgram s matched s' ∧
      Policy m fs' ∧ Related m primary loops framedRel fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans := by
  induction run generalizing fs plans s with
  | refl => exact ⟨[], fs, plans, s, .nil, .refl, policy, rel, rfl⟩
  | cons head _ ih =>
    obtain ⟨n, _, _, _, first, policy', rel', budget, _⟩ :=
      ranked_match_step ops tables separate policy rel safe head
    obtain ⟨_, fs', plans', s', aligned, rest, finalPolicy, after, bound⟩ :=
      ih policy' rel' (Finite.reachable_safe safe first)
    exact ⟨_, fs', plans', s', .cons n aligned, Finite.append first rest, finalPolicy, after, bound.trans budget⟩

theorem adequacy_for {m : Model} {primary : Spin.Site} {loops : Layout}
    {framedRel : List Footprint → Pool → Pool → Prop} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} (ops : Spin.Tree.Operations m primary framedRel) (tables : Tables (installed m primary) loops)
    (separate : loops.at primary.peer = none) (policy : Policy m fs)
    (rel : Related m primary loops framedRel fs plans t s) (safe : Finite.Safe (installed m primary).sourceProgram s) :
    Adequacy m primary loops framedRel plans t s := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ trace _ _ found
    obtain ⟨_, _, _, _, _, matched, _, after, _⟩ := match_steps ops tables separate policy rel safe trace
    exact progress_for ops tables separate after (Finite.reachable_safe safe matched) found
  · intro _ _ trace
    obtain ⟨_, _, _, _, aligned, matched, policy', after, budget⟩ :=
      match_steps ops tables separate policy rel safe trace
    exact ⟨_, _, _, _, aligned, matched, policy', after, budget, returns_for ops after⟩
  · intro target fair
    let sim : Fair.RankedSimulation (installed m primary).targetProgram (installed m primary).sourceProgram :=
      { related := fun t' s' => ∃ fs' plans', Policy m fs' ∧ Related m primary loops framedRel fs' plans' t' s' ∧
          t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans
        active := by
          rintro _ _ _ ⟨_, _, _, after, _⟩ live
          exact source_active ops after live
        step := by
          rintro _ _ _ _ _ ⟨_, _, policy', after, budget⟩ actualSafe actual
          obtain ⟨n, fs', plans', s', edge, nextPolicy, next, kept, rank⟩ :=
            ranked_match_step ops tables separate policy' after actualSafe actual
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

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
