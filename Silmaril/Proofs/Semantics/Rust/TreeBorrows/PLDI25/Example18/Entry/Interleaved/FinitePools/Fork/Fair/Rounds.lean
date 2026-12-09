module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Rank

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Fair
open PhaseScheduler (Model RelatedPrograms)
open PhaseScheduler.Peer.Adapter (MatchesSchedule physicalRank roundSchedule)

variable {tp sp : OpenCall.Program} {initial : Pool} {target : Run tp initial}
variable {enabled : Bool}

theorem Segment.steps {k l : Nat} {s last : Pool} {js : List Nat}
    (part : Segment (sp := sp) target enabled k s l last js) : Finite.Steps sp s js last := by
  induction part with
  | nil => exact .refl
  | round _ run _ ih => exact Finite.append run ih
  | finish _ _ _ run _ _ ih => exact Finite.append (Finite.of_scheduled run) ih

theorem Segment.append {k l m : Nat} {s mid last : Pool} {js rest : List Nat}
    (first : Segment (sp := sp) target enabled k s l mid js)
    (second : Segment (sp := sp) target enabled l mid m last rest) :
    Segment (sp := sp) target enabled k s m last (js ++ rest) := by
  induction first with
  | nil => exact second
  | round aligned run _ ih => simpa only [List.append_assoc] using Segment.round aligned run (ih second)
  | finish on atResult pos run found _ ih =>
    simpa only [List.append_assoc] using Segment.finish on atResult pos run found (ih second)

private theorem Segment.forward {k l : Nat} {s last : Pool} {js : List Nat}
    (interval : Segment (sp := sp) target enabled k s l last js) : k ≤ l := by
  induction interval with
  | nil => exact Nat.le_refl _
  | round _ _ _ later => omega
  | finish _ _ _ _ _ _ later => exact later

private theorem result_later {s s' : Pool} {js : List Nat} {i : Nat} {w : Source.Result}
    (run : Finite.Steps sp s js s') (found : s.threads[i]? = some (.inr w)) :
    s'.threads[i]? = some (.inr w) := by
  induction run with
  | refl => exact found
  | @cons s mid _ j _ _ edge _ ih =>
    have apart : i ≠ j := by
      rintro rfl
      obtain ⟨e, atI⟩ := step_active edge
      rw [found] at atI
      cases atI
    exact ih ((step_other edge (slot_bound found) apart).trans found)

private theorem selected_target {xs ys : List Nat} {i : Nat}
    (aligned : MatchesSchedule xs ys) (chosen : i ∈ ys) : i ∈ xs := by
  induction aligned with
  | nil => cases chosen
  | @cons j _ _ n _ ih =>
    rcases List.mem_append.mp chosen with early | later
    · have equal := List.eq_of_mem_replicate early
      subst i
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem j (ih later)

/-- A source index picked even though the covered target rounds never
select it must have finished. That result persists across later births. -/
theorem Segment.finish_of_omission {k l i : Nat} {s last : Pool} {js : List Nat}
    (part : Segment (sp := sp) target enabled k s l last js) (picked : i ∈ js)
    (omitted : ∀ j, k ≤ j → j < l → i ∉ target.schedule j) :
    ∃ value, last.threads[i]? = some (.inr value) := by
  induction part with
  | nil => cases picked
  | @round k l _ _ _ _ _ aligned _ rest ih =>
    have forward := Segment.forward rest
    rcases List.mem_append.mp picked with first | later
    · exact (omitted k (Nat.le_refl _) (by omega) (selected_target aligned first)).elim
    · exact ih later (fun j lower upper => omitted j (by omega) upper)
  | finish _ _ _ _ done rest ih =>
    rcases List.mem_append.mp picked with first | later
    · have equal := List.eq_of_mem_replicate first
      subst i
      exact ⟨_, result_later (Segment.steps rest) done⟩
    · exact ih later omitted

private theorem Segment.aligned {k l : Nat} {s last : Pool} {js : List Nat}
    (interval : Segment (sp := sp) target false k s l last js) :
    MatchesSchedule (roundSchedule target.schedule k (l - k)) js := by
  induction interval with
  | nil => simpa [roundSchedule] using MatchesSchedule.nil
  | @round k l _ _ _ _ _ aligned _ part ih =>
    have later := Segment.forward part
    have count : l - k = (l - (k + 1)) + 1 := by omega
    rw [count]
    exact append_alignment aligned ih
  | finish impossible => cases impossible

private structure AtRound (sim : IndexedSteps tp sp) (target : Pool) where
  pool : Pool
  rank : Nat → Nat
  related : sim.related rank target pool
  guard : sim.sourceGuard pool

variable {sim : CompletingSimulation tp sp enabled}
variable {k : Nat}

private theorem next_round (here : AtRound sim.toIndexedSteps (target.pool k)) :
    ∃ next : AtRound sim.toIndexedSteps (target.pool (k + 1)), ∃ js,
      Segment (sp := sp) target enabled k here.pool (k + 1) next.pool js ∧
        (js = [] → (target.pool (k + 1)).threads.length = (target.pool k).threads.length) ∧
        ∀ j, j < (target.pool k).threads.length → j ∉ js →
          next.rank j ≤ here.rank j ∧ (j ∈ target.schedule k → next.rank j < here.rank j) := by
  obtain ⟨js, rank, last, aligned, steps, held, noGrowth, ranks⟩ :=
    match_indexed_steps sim.toIndexedSteps here.related here.guard (target.steps k)
  refine ⟨⟨last, rank, held, sim.after here.guard steps⟩, js, ?_, noGrowth, ranks⟩
  simpa using (Segment.round (finishEnabled := enabled) aligned steps Segment.nil)

private theorem force_slot {k i : Nat} (fair : target.Fair) (here : AtRound sim.toIndexedSteps (target.pool k))
    (live : activeAt here.pool i) :
    ∃ (l : Nat) (next : AtRound sim.toIndexedSteps (target.pool l)) (js : List Nat),
      Segment (sp := sp) target enabled k here.pool l next.pool js ∧ i ∈ js := by
  rcases sim.cover here.related here.guard live with active | ⟨on, v, w, n, rank, last, atResult, positive, steps, found, held⟩
  · obtain ⟨e, lookup⟩ := live
    obtain ⟨next, js, part, _, ranks⟩ := next_round (sim := sim) here
    by_cases selected : i ∈ js
    · exact ⟨k + 1, next, js, part, selected⟩
    · have smaller := (ranks i (slot_bound active.choose_spec) selected).2 (fair k i active)
      have live' : activeAt next.pool i :=
        ⟨e, (steps_other (Segment.steps part) (slot_bound lookup) selected).trans lookup⟩
      obtain ⟨l, final, rest, tail, found⟩ := force_slot fair next live'
      exact ⟨l, final, js ++ rest, Segment.append part tail, List.mem_append_right _ found⟩
  · refine ⟨k, ⟨last, rank, held, sim.after here.guard (Finite.of_scheduled steps)⟩, List.replicate n i, ?_, ?_⟩
    · simpa using (Segment.finish (run := target) on atResult positive steps found Segment.nil)
    · simp [positive]
termination_by here.rank i

private theorem sum_le {slots : List Nat} {a b : Nat → Nat}
    (bounds : ∀ j ∈ slots, a j ≤ b j) : (slots.map a).sum ≤ (slots.map b).sum := by
  induction slots with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    exact Nat.add_le_add (bounds _ (by simp)) (ih fun j h => bounds j (List.mem_cons_of_mem _ h))

private theorem sum_strict {slots : List Nat} {a b : Nat → Nat}
    (bounds : ∀ j ∈ slots, a j ≤ b j) {i : Nat} (member : i ∈ slots) (strict : a i < b i) :
    (slots.map a).sum < (slots.map b).sum := by
  induction slots with
  | nil => simp at member
  | cons j js ih =>
    have tailBounds : ∀ k ∈ js, a k ≤ b k := fun k h => bounds k (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | inTail
    · exact Nat.add_lt_add_of_lt_of_le strict (sum_le tailBounds)
    · exact Nat.add_lt_add_of_le_of_lt (bounds j (by simp)) (ih tailBounds inTail)

private def totalRank (p : Pool) (rank : Nat → Nat) : Nat := ((List.range p.threads.length).map rank).sum

private theorem first_selection {program : OpenCall.Program} {p q : Pool} {schedule : List Nat}
    (run : Finite.Steps program p schedule q) (nonempty : schedule ≠ []) :
    ∃ i, i ∈ schedule ∧ activeAt p i := by
  cases run with
  | refl => exact (nonempty rfl).elim
  | cons edge _ => exact ⟨_, List.mem_cons_self, step_active edge⟩

private theorem force_progress {k : Nat} (here : AtRound sim.toIndexedSteps (target.pool k)) :
    ∃ (l : Nat) (next : AtRound sim.toIndexedSteps (target.pool l)) (js : List Nat),
      Segment (sp := sp) target enabled k here.pool l next.pool js ∧ js ≠ [] := by
  obtain ⟨next, js, part, noGrowth, ranks⟩ := next_round (sim := sim) here
  by_cases empty : js = []
  · obtain ⟨i, selected, active⟩ := first_selection (target.steps k) (target.nonempty k)
    have strict : totalRank (target.pool (k + 1)) next.rank < totalRank (target.pool k) here.rank := by
      unfold totalRank
      rw [noGrowth empty]
      apply sum_strict (i := i)
      · intro j old
        exact (ranks j (List.mem_range.mp old) (by simp [empty])).1
      · exact List.mem_range.mpr (slot_bound active.choose_spec)
      · exact (ranks i (slot_bound active.choose_spec) (by simp [empty])).2 selected
    obtain ⟨l, final, rest, tail, positive⟩ := force_progress next
    exact ⟨l, final, js ++ rest, Segment.append part tail, by simpa [empty]⟩
  · exact ⟨k + 1, next, js, part, empty⟩
termination_by totalRank (target.pool k) here.rank

private theorem cover_slots (fair : target.Fair) {k k₀ : Nat} {start : Pool} {done : List Nat}
    (here : AtRound sim.toIndexedSteps (target.pool k))
    (part : Segment (sp := sp) target enabled k₀ start k here.pool done) (slots : List Nat) :
    ∃ (l : Nat) (last : AtRound sim.toIndexedSteps (target.pool l)) (js : List Nat),
      k ≤ l ∧ Segment (sp := sp) target enabled k₀ start l last.pool js ∧ js ≠ [] ∧
      (∀ i ∈ done, i ∈ js) ∧ (∀ i ∈ slots, activeAt start i → i ∈ js) := by
  classical
  induction slots generalizing k done with
  | nil =>
    by_cases empty : done = []
    · obtain ⟨l, next, js, later, positive⟩ := force_progress here
      exact ⟨l, next, done ++ js, Segment.forward later, Segment.append part later,
        by simpa [empty], fun _ h => List.mem_append_left _ h, by simp⟩
    · exact ⟨k, here, done, Nat.le_refl _, part, empty, fun _ h => h, by simp⟩
  | cons i slots ih =>
    by_cases need : activeAt start i ∧ i ∉ done
    · obtain ⟨e, looked⟩ := need.1
      have active : activeAt here.pool i :=
        ⟨e, (steps_other (Segment.steps part) (slot_bound looked) need.2).trans looked⟩
      obtain ⟨m, mid, extra, next, picked⟩ := force_slot fair here active
      obtain ⟨l, last, js, later, all, positive, kept, covered⟩ :=
        ih mid (Segment.append part next)
      refine ⟨l, last, js, Nat.le_trans (Segment.forward next) later, all, positive, ?_, ?_⟩
      · exact fun j h => kept j (List.mem_append_left _ h)
      · intro j mem live
        rcases List.mem_cons.mp mem with rfl | mem
        · exact kept _ (List.mem_append_right _ picked)
        · exact covered j mem live
    · obtain ⟨l, last, js, later, all, positive, kept, covered⟩ := ih here part
      refine ⟨l, last, js, later, all, positive, kept, ?_⟩
      intro j mem live
      rcases List.mem_cons.mp mem with rfl | mem
      · exact kept _ (Classical.byContradiction fun omitted => need ⟨live, omitted⟩)
      · exact covered j mem live

private theorem cover_round (fair : target.Fair) (here : AtRound sim.toIndexedSteps (target.pool k)) :
    ∃ (l : Nat) (last : AtRound sim.toIndexedSteps (target.pool l)) (js : List Nat), k < l ∧
      Segment (sp := sp) target enabled k here.pool l last.pool js ∧ js ≠ [] ∧ Covers here.pool js := by
  -- Consume at least one actual target round at each source boundary.
  obtain ⟨next, _, first, _, _⟩ := next_round (sim := sim) here
  obtain ⟨l, last, js, later, part, positive, _, coverage⟩ :=
    cover_slots fair next first (List.range here.pool.threads.length)
  exact ⟨l, last, js, by omega, part, positive,
    fun i live => coverage i (List.mem_range.mpr (slot_bound live.choose_spec)) live⟩

theorem match_completing_rounds {tp sp : OpenCall.Program} {t s : Pool} {enabled : Bool}
    (sim : CompletingSimulation tp sp enabled) {r : Nat → Nat} (related : sim.related r t s)
    (guard : sim.sourceGuard s) (target : Run tp t) (fair : target.Fair) :
    ∃ source : Run sp s, source.Fair ∧
      ∃ (index : Nat → Nat) (ranks : Nat → Nat → Nat), index 0 = 0 ∧ ranks 0 = r ∧
        (∀ n, sim.related (ranks n) (target.pool (index n)) (source.pool n)) ∧
        ∀ n, index n < index (n + 1) ∧
          Segment (sp := sp) target enabled (index n) (source.pool n)
            (index (n + 1)) (source.pool (n + 1)) (source.schedule n) := by
  let initial : (k : Nat) × AtRound sim.toIndexedSteps (target.pool k) :=
    ⟨0, ⟨s, r, target.start.symm ▸ related, guard⟩⟩
  let witness (here : (k : Nat) × AtRound sim.toIndexedSteps (target.pool k)) :=
    cover_round (sim := sim) fair here.2
  let next (here : (k : Nat) × AtRound sim.toIndexedSteps (target.pool k)) :
      (k : Nat) × AtRound sim.toIndexedSteps (target.pool k) :=
    ⟨(witness here).choose, (witness here).choose_spec.choose⟩
  let boundaries : Nat → (k : Nat) × AtRound sim.toIndexedSteps (target.pool k) := Nat.rec initial fun _ here => next here
  let evidence (n : Nat) := (witness (boundaries n)).choose_spec.choose_spec.choose_spec
  let source : Run sp s :=
    ⟨fun n => (boundaries n).2.pool,
      fun n => (witness (boundaries n)).choose_spec.choose_spec.choose,
      rfl, fun n => Segment.steps (evidence n).2.1,
      fun n => (evidence n).2.2.1⟩
  exact ⟨source, fun n => (evidence n).2.2.2, fun n => (boundaries n).1,
    fun n => (boundaries n).2.rank, rfl, rfl, fun n => (boundaries n).2.related,
    fun n => ⟨(evidence n).1, (evidence n).2.1⟩⟩

theorem match_indexed_rounds {tp sp : OpenCall.Program} {t s : Pool}
    (sim : IndexedSimulation tp sp) {r : Nat → Nat} (related : sim.related r t s)
    (guard : sim.sourceGuard s) (target : Run tp t) (fair : target.Fair) :
    ∃ source : Run sp s, source.Fair ∧
      ∃ (index : Nat → Nat) (ranks : Nat → Nat → Nat), index 0 = 0 ∧ ranks 0 = r ∧
        (∀ n, sim.related (ranks n) (target.pool (index n)) (source.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) := by
  let full : CompletingSimulation tp sp false :=
    { toIndexedSteps := sim.toIndexedSteps, cover := fun held _ live => .inl (sim.active held live) }
  obtain ⟨source, fairS, index, ranks, start, first, held, parts⟩ :=
    match_completing_rounds full related guard target fair
  refine ⟨source, fairS, index, ranks, start, first, held, ?_⟩
  intro n
  obtain ⟨later, part⟩ := parts n
  exact ⟨index (n + 1) - index n, by omega, by omega, Segment.aligned part⟩

theorem match_rounds_for {tp sp : OpenCall.Program} {t s : Pool}
    (sim : RankedSimulation tp sp) (related : sim.related t s)
    (safe : Finite.Safe sp s) (target : Run tp t) (fair : target.Fair) :
    ∃ source : Run sp s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, sim.related (target.pool (index n)) (source.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) := by
  obtain ⟨source, fairS, index, _, start, _, held, aligned⟩ :=
    match_indexed_rounds (indexed_of_physical sim) (r := physicalRank t) ⟨rfl, related⟩ safe target fair
  exact ⟨source, fairS, index, start, fun n => (held n).2, aligned⟩

theorem match_rounds {m : Model} {fs : List Footprint} {t s : Pool}
    (programs : RelatedPrograms m) (policy : Policy m fs) (related : Finite.Related m fs t s)
    (safe : Finite.Safe m.sourceProgram s) (target : Run m.targetProgram t) (fair : target.Fair) :
    ∃ source : Run m.sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, ∃ footprints : Nat → List Footprint,
        index 0 = 0 ∧
        (∀ n, Policy m (footprints n) ∧ Finite.Related m (footprints n) (target.pool (index n)) (source.pool n)) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) := by
  obtain ⟨source, sourceFair, index, start, related', aligned⟩ :=
    match_rounds_for (finite_ranked programs) ⟨fs, policy, related⟩ safe target fair
  exact ⟨source, sourceFair, index, (fun n => (related' n).choose), start,
    (fun n => (related' n).choose_spec), aligned⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair
