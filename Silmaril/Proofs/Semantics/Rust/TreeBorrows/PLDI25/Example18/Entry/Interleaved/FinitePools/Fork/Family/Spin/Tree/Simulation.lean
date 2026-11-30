module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Ordinary
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryMain
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryPeers
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryReplay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.EntryTables
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Birth
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Prefix
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Plans

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools (Footprint Policy)
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site Cycling)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed Programs)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (match_caller_framed match_peer_for caller_ready_framed peer_ready_for install_step ordinary_lookup alias_transport loop_tables)
open PhaseScheduler (Model)
open PhaseScheduler.Peer.Adapter (MatchesSchedule Observes physicalRank roundSchedule)

private theorem pending_active {r : OpenCall.ScalarRel} {plan : Plan} {t s : Pool} {i : Nat}
    (code : PendingCode r plan t.threads[i]? s.threads[i]?) : activeAt t i ∧ activeAt s i := by
  obtain ⟨eT, eS, target, source, _⟩ := code
  exact ⟨⟨eT, target⟩, ⟨eS, source⟩⟩

private theorem after_ordinary_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' s' : Pool}
    {i n : Nat} (rel : RelatedUsing m framedRel site fs plans t s)
    (visible : Family.pendingAt (maskPlans plans) i = none)
    (framed : framedRel fs (view site plans t') (view site plans s'))
    (cycle : Cycling site t'.threads[site.peer + 1]? s'.threads[site.peer + 1]?)
    (actual : Step (installed m site).targetProgram t i [] t')
    (source : Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s')
    (keeps : ∀ {j : Nat} {f : Footprint}, fs[j]? = some f → j + 1 ≠ i → ∀ {p : Sparse.Place}, p ∈ f →
      PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state) :
    RelatedUsing m framedRel site fs plans t' s' := by
  refine ⟨rel.length, framed, rel.loopPlace, rel.loopOrdinary, cycle, ?_⟩
  intro j plan atPlan
  have apart : j + 1 ≠ i := by
    intro eq
    rw [← eq, pending_view, atPlan] at visible
    cases visible
  have cert := rel.atPending atPlan
  obtain ⟨⟨_, activeT⟩, ⟨_, activeS⟩⟩ := pending_active cert.code
  have keepT := Fair.steps_other (.cons actual .refl) (List.getElem?_eq_some_iff.mp activeT).1
    (by simpa using apart)
  have keepS := Fair.steps_other source (List.getElem?_eq_some_iff.mp activeS).1
    (fun member => apart (List.eq_of_mem_replicate member))
  refine ⟨⟨cert.certified, cert.footprint, ?_⟩, ?_⟩
  · rw [keepT, keepS]
    exact cert.code
  · intro p member
    obtain ⟨byteT, byteS⟩ := keeps cert.footprint apart member
    simpa only [PublicAt, byteT.heap, byteS.heap] using cert.publicByte p member

private theorem lookup_pending {plans : Plans} {j : Nat} {plan : Plan}
    (found : plans[j]?.join = some plan) : plans[j]? = some (some plan) := by
  cases h : plans[j]? with
  | none => rw [h] at found; cases found
  | some p => rw [h] at found; exact congrArg some found

theorem match_caller_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {spawned : List Source.Expr}
    (ops : Operations m site framedRel) (policy : Policy m fs) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t 0 spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ n s', Finite.Steps (installed m site).sourceProgram s (List.replicate n 0) s' ∧
        RelatedUsing m framedRel site fs plans t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
        ∀ {j : Nat} {f : Footprint}, fs[j]? = some f → ∀ {p : Sparse.Place}, p ∈ f →
          PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state := by
  obtain ⟨rfl, length, n, s', run, framed, cycle, rank, keeps⟩ :=
    ops.callerStep policy rel.framed rel.loop safe actual
  refine ⟨rfl, length, n, s', run, after_ordinary_for rel rfl framed cycle actual run ?_, rank, keeps⟩
  intro j f found _ p member
  exact keeps found member

theorem ranked_match_step_for_keeps {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (ops : Operations m site framedRel) (policy : Policy m fs)
    (rel : RelatedUsing m framedRel site fs plans t s) (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ RelatedUsing m framedRel site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) ∧
      ∀ {k : Nat}, k + 1 ≠ i → k < fs.length → fs'[k]? = fs[k]? ∧ plans'[k]? = plans[k]? := by
  cases i with
  | zero =>
    obtain ⟨empty, length, n, s', run, next, rank, _⟩ := match_caller_for ops policy rel safe actual
    exact ⟨n, fs, plans, s', run, policy, next, congrArg (· + remaining plans) length,
      fun h => ⟨rfl, empty, rank h⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ j =>
    cases atPlan : plans[j]?.join with
    | none =>
      have visible : Family.pendingAt (maskPlans plans) (j + 1) = none := by rw [pending_view, atPlan]; rfl
      obtain ⟨rfl, length, s', edge, framed, cycle, keeps⟩ :=
        match_peer_for ops.transport ops.loopTables policy rel.framed rel.loopPlace rel.loop visible actual
      have run : Finite.Steps (installed m site).sourceProgram s (List.replicate 1 (j + 1)) s' := .cons edge .refl
      exact ⟨1, fs, plans, s', run, policy, after_ordinary_for rel visible framed cycle actual run keeps.2,
        congrArg (· + remaining plans) length, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
    | some plan =>
      have found := lookup_pending atPlan
      by_cases ordinary : spawned = []
      · subst spawned
        obtain ⟨length, s', edge, next, _, _⟩ := match_prefix_for ops.transport policy rel found actual
        exact ⟨1, fs, plans, s', .cons edge .refl, policy, next, congrArg (· + remaining plans) length, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
      · obtain ⟨_, policy', s', birth, next, spent⟩ := match_birth_for ops.transport.frames ops.transport.append policy rel found actual ordinary
        refine ⟨1, _, _, s', .cons birth.sourceStep .refl, policy', next, ?_, nofun, ?_⟩
        · rw [birth.lengths.1]
          omega
        · intro k apart bound
          have different : k ≠ j := fun same => apart (congrArg Nat.succ same)
          refine ⟨?_, consume_other plan (rel.length.symm ▸ bound) different⟩
          rw [splitFootprints, List.getElem?_append_left (by simpa using bound),
            List.getElem?_set_ne different.symm]

theorem ranked_match_step_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (ops : Operations m site framedRel) (policy : Policy m fs)
    (rel : RelatedUsing m framedRel site fs plans t s) (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ RelatedUsing m framedRel site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) := by
  obtain ⟨n, newFs, newPlans, next, run, newPolicy, related, count, rank, _⟩ :=
    ranked_match_step_for_keeps ops policy rel safe actual
  exact ⟨n, newFs, newPlans, next, run, newPolicy, related, count, rank⟩

theorem match_steps_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (ops : Operations m site framedRel) (policy : Policy m fs) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (run : Finite.Steps (installed m site).targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps (installed m site).sourceProgram s matched s' ∧ Policy m fs' ∧ RelatedUsing m framedRel site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans := by
  induction run generalizing fs plans s with
  | refl => exact ⟨[], fs, plans, s, .nil, .refl, policy, rel, rfl⟩
  | cons head _ ih =>
    obtain ⟨n, _, _, _, first, policy', rel', budget, _⟩ := ranked_match_step_for ops policy rel safe head
    obtain ⟨_, fs', plans', s', aligned, rest, finalPolicy, after, bound⟩ :=
      ih policy' rel' (Finite.reachable_safe safe first)
    exact ⟨_, fs', plans', s', .cons n aligned, Finite.append first rest, finalPolicy, after, bound.trans budget⟩

theorem progress_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (ops : Operations m site framedRel) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) (found : t.threads[i]? = some (.inl e)) :
    ∃ spawned next, Step (installed m site).targetProgram t i spawned next := by
  cases i with
  | zero =>
    obtain ⟨_, edge⟩ := ops.callerProgress rel.framed safe found
    exact ⟨[], _, edge⟩
  | succ j =>
    cases atPlan : plans[j]?.join with
    | none =>
      have visible : Family.pendingAt (maskPlans plans) (j + 1) = none := by rw [pending_view, atPlan]; rfl
      obtain ⟨_, _, edge⟩ := peer_ready_for ops.loopTables (ops.transport.frames rel.framed) rel.loopPlace rel.loop visible found
      exact ⟨[], _, empty_step_iff.mpr (.run found edge)⟩
    | some _ => exact pending_progress_for ops.transport rel (lookup_pending atPlan)

theorem returns_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {i : Nat} {v : Source.Result} (ops : Operations m site framedRel) (rel : RelatedUsing m framedRel site fs plans t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes (installed m site) i t v s w := by
  have apart : i ≠ site.peer + 1 := by
    rintro rfl
    obtain ⟨_, _, loopT, _, _⟩ := cycle_at rel.loop
    rw [found] at loopT
    cases loopT
  have visible : Family.pendingAt (maskPlans plans) i = none := by
    cases i with
    | zero => rfl
    | succ j =>
      rw [pending_view]
      cases h : plans[j]? with
      | none => rfl
      | some c =>
        cases c with
        | none => rfl
        | some plan =>
          obtain ⟨⟨_, live⟩, _⟩ := pending_active (rel.atPending h).code
          rw [found] at live
          cases live
  have atTarget := (ordinary_lookup (site := site) visible apart).trans found
  obtain ⟨w, atSource, obs⟩ := ops.returned rel.framed atTarget
  exact ⟨w, (ordinary_lookup (site := site) visible apart).symm.trans atSource, obs⟩

theorem adequacy_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (ops : Operations m site framedRel) (policy : Policy m fs) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : Finite.Adequacy (installed m site) t s := by
  constructor
  · intro _ _ run _ _ found
    obtain ⟨_, _, _, _, _, sourceRun, _, after, _⟩ := match_steps_for ops policy rel safe run
    exact progress_for ops after (Finite.reachable_safe safe sourceRun) found
  · intro _ _ _ _ run found
    obtain ⟨matched, _, _, s', aligned, sourceRun, _, after, _⟩ := match_steps_for ops policy rel safe run
    obtain ⟨w, foundS, obs⟩ := returns_for ops after found
    exact ⟨matched, s', w, aligned, sourceRun, foundS, obs⟩

private theorem source_active_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool} {i : Nat}
    (ops : Operations m site framedRel) (rel : RelatedUsing m framedRel site fs plans t s) (live : activeAt s i) : activeAt t i := by
  obtain ⟨e, atSource⟩ := live
  have lengths := view_frames_length (m := m) (ops.transport.frames rel.framed)
  have inTarget : i < t.threads.length := by
    have inSource := (List.getElem?_eq_some_iff.mp atSource).1
    omega
  have atTarget : t.threads[i]? = some t.threads[i] := List.getElem?_eq_some_iff.mpr ⟨inTarget, rfl⟩
  generalize t.threads[i] = thread at atTarget
  cases thread with
  | inl e => exact ⟨e, atTarget⟩
  | inr v =>
    obtain ⟨_, done, _⟩ := returns_for ops rel atTarget
    rw [atSource] at done
    cases done

theorem match_rounds_for {m : Model} {framedRel : List Footprint → Pool → Pool → Prop} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (ops : Operations m site framedRel) (policy : Policy m fs) (rel : RelatedUsing m framedRel site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (target : Fair.Run (installed m site).targetProgram t) (fair : target.Fair) :
    ∃ source : Fair.Run (installed m site).sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧ RelatedUsing m framedRel site fs' plans' (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) := by
  let sim : Fair.RankedSimulation (installed m site).targetProgram (installed m site).sourceProgram := {
    related := fun t' s' => ∃ fs' plans', Policy m fs' ∧ RelatedUsing m framedRel site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans
    active := by
      rintro _ _ _ ⟨_, _, _, after, _⟩ live
      exact source_active_for ops after live
    step := by
      rintro _ _ _ _ _ ⟨_, _, policy', after, budget⟩ actualSafe actual
      obtain ⟨n, fs', plans', s', edge, nextPolicy, next, kept, rank⟩ :=
        ranked_match_step_for ops policy' after actualSafe actual
      exact ⟨n, s', edge, ⟨fs', plans', nextPolicy, next, kept.trans budget⟩, fun zero => (rank zero).2⟩ }
  exact Fair.match_rounds_for sim ⟨fs, plans, policy, rel, rfl⟩ safe target fair

theorem alias_operations {m : Model} {site : Site} (programs : Programs m site) :
    Operations m site (Example18.Entry.Interleaved.FinitePools.Aliases.Related m) where
  transport := alias_transport programs
  loopTables := loop_tables programs
  callerProgress := by
    intro _ _ _ _ _ framed safe found
    obtain ⟨_, _, edge⟩ := caller_ready_framed programs framed safe found
    exact ⟨_, empty_step_iff.mpr (.run found (install_step programs.targetFree edge))⟩
  callerStep := match_caller_framed programs
  returned := by
    intro _ _ _ _ _ framed found
    obtain ⟨w, atSource, obs⟩ :=
      Example18.Entry.Interleaved.FinitePools.Aliases.returns programs.caller framed found
    exact ⟨w, atSource, obs.1, obs.2.1, fun eq => by
      obtain ⟨related, byte, targetEnded, sourceEnded⟩ := obs.2.2 eq
      exact ⟨related, byte, targetEnded, sourceEnded⟩⟩

theorem match_caller {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s t' : Pool} {spawned : List Source.Expr}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t 0 spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ n s', Finite.Steps (installed m site).sourceProgram s (List.replicate n 0) s' ∧
        Related m site fs plans t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
        ∀ {j : Nat} {f : Footprint}, fs[j]? = some f → ∀ {p : Sparse.Place}, p ∈ f →
          PhaseScheduler.Peer.Keeps p t.state t'.state ∧ PhaseScheduler.Peer.Keeps p s.state s'.state :=
  match_caller_for (alias_operations programs) policy rel safe actual

theorem ranked_match_step {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {i : Nat} {spawned : List Source.Expr} (programs : Programs m site) (policy : Policy m fs)
    (rel : Related m site fs plans t s) (safe : Finite.Safe (installed m site).sourceProgram s)
    (actual : Step (installed m site).targetProgram t i spawned t') :
    ∃ n fs' plans' s', Finite.Steps (installed m site).sourceProgram s (List.replicate n i) s' ∧
      Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      (n = 0 → i = 0 ∧ spawned = [] ∧ physicalRank t' i < physicalRank t i) :=
  ranked_match_step_for (alias_operations programs) policy rel safe actual

theorem match_steps {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s t' : Pool}
    {schedule : List Nat} (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (run : Finite.Steps (installed m site).targetProgram t schedule t') :
    ∃ matched fs' plans' s', MatchesSchedule schedule matched ∧
      Finite.Steps (installed m site).sourceProgram s matched s' ∧ Policy m fs' ∧ Related m site fs' plans' t' s' ∧
      t'.threads.length + remaining plans' = t.threads.length + remaining plans :=
  match_steps_for (alias_operations programs) policy rel safe run

theorem progress {m : Model} {site : Site} {fs : List Footprint} {plans : Plans}
    {t s : Pool} {i : Nat} {e : Source.Expr} (programs : Programs m site) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) (found : t.threads[i]? = some (.inl e)) :
    ∃ spawned next, Step (installed m site).targetProgram t i spawned next :=
  progress_for (alias_operations programs) rel safe found

theorem returns {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    {i : Nat} {v : Source.Result} (programs : Programs m site) (rel : Related m site fs plans t s)
    (found : t.threads[i]? = some (.inr v)) :
    ∃ w, s.threads[i]? = some (.inr w) ∧ Observes (installed m site) i t v s w :=
  returns_for (alias_operations programs) rel found

theorem adequacy {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) : Finite.Adequacy (installed m site) t s :=
  adequacy_for (alias_operations programs) policy rel safe

theorem match_rounds {m : Model} {site : Site} {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m site) (policy : Policy m fs) (rel : Related m site fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s)
    (target : Fair.Run (installed m site).targetProgram t) (fair : target.Fair) :
    ∃ source : Fair.Run (installed m site).sourceProgram s, source.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧ Related m site fs' plans' (target.pool (index n)) (source.pool n) ∧
          (target.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        ∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule target.schedule (index n) count) (source.schedule n) :=
  match_rounds_for (alias_operations programs) policy rel safe target fair


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
