module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family (Plan Certified Birth)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer (Keeps Unprotected)
open PhaseScheduler.Peer.Adapter (physicalRank Observes)
open Concurrent (PoolStep PoolSteps PoolSafe)
open OpenCall (seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

private theorem index_lt {α : Type} {xs : List α} {i : Nat} {x : α}
    (found : xs[i]? = some x) : i < xs.length :=
  (List.getElem?_eq_some_iff.mp found).1

private theorem append_other (p : Pool) (i : Nat) (next : Thread) (child : Source.Expr)
    {k : Nat} (old : k < p.threads.length) (other : i ≠ k) :
    (replaceAndAppend p i next p.state [child]).threads[k]? = p.threads[k]? := by
  rw [replaceAndAppend, Concurrent.Pool.replace,
    List.getElem?_append_left (by simpa using old), List.getElem?_set_ne other]

private theorem append_child (p : Pool) (i : Nat) (next : Thread) (child : Source.Expr) :
    (replaceAndAppend p i next p.state [child]).threads[p.threads.length]? = some (asThread child) := by
  rw [replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_right (by simp)]
  simp

theorem caller_at_birth {phase : Slot → Slot → Prop} {program : OpenCall.Program}
    {t s t' s' : Pool} {j : Nat} {plan : Plan}
    (caller : AtCaller phase t s) (birth : Birth program (j + 1) plan t s t' s') :
    AtCaller phase t' s' := by
  obtain ⟨a, b, atT, atS, paired⟩ := caller
  have lookups := birth.oldLookups 0 (index_lt atT) (Nat.zero_ne_add_one j)
  exact ⟨a, b, lookups.1.trans atT, lookups.2.trans atS, by simpa only [birth.states.1, birth.states.2]⟩

theorem match_certified_birth {m : Model} {phase : Slot → Slot → Prop}
    {fs : List Footprint} {t s t' : Pool} {j : Nat} {plan : Plan} {spawned : List Source.Expr}
    (policy : Policy m fs) (cert : Certified m fs j plan t s)
    (length : t.threads.length = s.threads.length) (caller : AtCaller phase t s)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [plan.childT] ∧ Policy m (splitFootprints fs j plan.parent plan.child) ∧
      ∃ s', Birth m.sourceProgram (j + 1) plan t s t' s' ∧ AtCaller phase t' s' ∧
        t'.threads[j + 1]? = some (.inl (seq (.val [.poison]) plan.parentT)) ∧
        s'.threads[j + 1]? = some (.inl (seq (.val [.poison]) plan.parentS)) := by
  obtain ⟨rfl, rfl⟩ := fork_selected_inv cert.target actual
  let t' := replaceAndAppend t (j + 1) (.inl (seq (.val [.poison]) plan.parentT)) t.state [plan.childT]
  let s' := replaceAndAppend s (j + 1) (.inl (seq (.val [.poison]) plan.parentS)) s.state [plan.childS]
  have birth : Birth m.sourceProgram (j + 1) plan t s t' s' := by
    refine ⟨fork_selected cert.source, ⟨rfl, rfl⟩, ⟨?_, ?_⟩, ⟨append_child .., ?_⟩, ?_⟩
    · simp [t', replaceAndAppend, Concurrent.Pool.replace]
    · simp [s', replaceAndAppend, Concurrent.Pool.replace]
    · rw [length]
      exact append_child ..
    · intro k old apart
      exact ⟨append_other _ _ _ _ old apart.symm, append_other _ _ _ _ (length ▸ old) apart.symm⟩
  refine ⟨rfl, split_policy policy cert.split, s', birth, caller_at_birth caller birth, ?_, ?_⟩
  · rw [replaceAndAppend, Concurrent.Pool.replace,
      List.getElem?_append_left (by simpa using index_lt cert.target),
      List.getElem?_set_self (index_lt cert.target)]
  · dsimp only [s']
    rw [replaceAndAppend, Concurrent.Pool.replace,
      List.getElem?_append_left (by simpa using index_lt cert.source),
      List.getElem?_set_self (index_lt cert.source)]

theorem project_caller_safe {program : OpenCall.Program} {s : Pool} {thread : Thread}
    (found : s.threads[0]? = some thread) (safe : Finite.Safe program s)
    (ordinary : ReplayNoFork program (thread, s.state)) :
    PoolSafe (Example18.Entry.Scheduled.Step program) (runtimePool (thread, s.state)) := by
  intro schedule last run i e live
  obtain ⟨next, singleton, replay, atReal⟩ := replay_slot found run
  have zero : i = 0 := by
    have bound := index_lt live
    rw [singleton] at bound
    simpa using Nat.lt_succ_iff.mp bound
  subst i
  have code : next = .inl e := by simpa [singleton] using live
  subst next
  obtain ⟨spawned, endpoint, step⟩ := safe (Finite.of_scheduled replay) atReal
  obtain ⟨result, focus⟩ : ∃ result, Fork.Step program (runtimePool (.inl e, last.state)) 0 spawned result := by
    cases step with
    | run lookup prim =>
      cases Option.some.inj (atReal.symm.trans lookup)
      exact ⟨_, .run rfl prim⟩
  have noSpawn := ordinary run live focus
  subst spawned
  cases empty_step_iff.mp step with
  | run lookup edge =>
    cases Option.some.inj (atReal.symm.trans lookup)
    exact ⟨_, _, edge⟩

theorem close_caller {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Pool} {child : CallId} {via : Sparse.NumericTag}
    (held : LiveFrame m borrow reads child via t.state s.state)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (atT : t.threads[0]? = some (.inl (seq (Callee.Read.Scoped.exit child (.pointer borrow.location via)) m.restFT)))
    (atS : s.threads[0]? = some (.inl (seq (Callee.Read.Scoped.exit child (.pointer borrow.location via)) m.restFS))) :
    ∃ t' s', Fork.Step m.targetProgram t 0 [] t' ∧ Fork.Step m.sourceProgram s 0 [] s' ∧
      AtCaller (Local m borrow reads) t' s' ∧
      Callee.Read.Scoped.Protected.Released child t'.state s'.state ∧
      (Callee.Read.Scoped.Protected.ChildOwners m borrow.location borrow.old via child).erase child = m.owners ∧
      ∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]? := by
  let ptr := Sparse.Scalar.pointer borrow.location via
  let frames (rest : Source.Expr) : List Source.Frame :=
    [.letRhs none (.val [ptr]), .letRhs none rest]
  obtain ⟨closeT, _, closeS, parent, _, owners, released⟩ :=
    Callee.Read.Scoped.Protected.close held.world (frames m.restFT) (frames m.restFS)
  let nextT : Thread := .inl (seq (seq (.val [.poison]) (.val [ptr])) m.restFT)
  let nextS : Thread := .inl (seq (seq (.val [.poison]) (.val [ptr])) m.restFS)
  let t' := t.replace 0 nextT (Callee.Read.Scoped.closed t.state child)
  let s' := s.replace 0 nextS (Callee.Read.Scoped.closed s.state child)
  have ready : Ready m reads t'.state s'.state := by
    have sites p hp := Callee.Read.Scoped.Protected.close_read held.world (readApart p hp) (held.reads p hp)
    exact ⟨held.parent, sites, sites⟩
  refine ⟨t', s', empty_step_iff.mpr (.run atT closeT), empty_step_iff.mpr (.run atS closeS),
    ⟨nextT, nextS, ?_, ?_, .resume ready⟩, released, owners, ?_⟩
  · exact List.getElem?_set_self (index_lt atT)
  · exact List.getElem?_set_self (index_lt atS)
  · intro i apart
    exact ⟨List.getElem?_set_ne apart.symm, List.getElem?_set_ne apart.symm⟩

theorem local_replay {program : OpenCall.Program} {p : Pool} {n : Nat}
    {first last : Thread} {before after : Sparse.State}
    (run : Concurrent.LocalSteps (Entry.Scheduled.Step program) n first before last after)
    (atSlot : p.threads[0]? = some first) (state : p.state = before) :
    ∃ p', Finite.Steps program p (List.replicate n 0) p' ∧
      p'.threads[0]? = some last ∧ p'.state = after ∧
      ∀ i, i ≠ 0 → p'.threads[i]? = p.threads[i]? := by
  induction run generalizing p with
  | refl =>
    exact ⟨p, .refl, atSlot, state, fun _ _ => rfl⟩
  | cons step _ ih =>
    have physical := empty_step_iff.mpr (.run atSlot (state.symm ▸ step))
    obtain ⟨p', tail, lookup, state', others⟩ :=
      ih (p := p.replace 0 _ _) (List.getElem?_set_self (index_lt atSlot)) rfl
    refine ⟨p', .cons physical tail, lookup, state', ?_⟩
    intro i apart
    exact (others i apart).trans (List.getElem?_set_ne apart.symm)


theorem caller_progress {m : Model} {phase : Slot → Slot → Prop}
    {site : Sparse.Place → Prop} {t s : Pool} {e : Source.Expr}
    (machine : PhysicalCallerFor m phase
      (fun x => PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool x)) site)
    (caller : AtCaller phase t s) (safe : Finite.Safe m.sourceProgram s)
    (ordinary : ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state))
    (running : t.threads[0]? = some (.inl e)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' := by
  obtain ⟨a, b, atT, atS, phase⟩ := caller
  cases Option.some.inj (atT.symm.trans running)
  obtain ⟨next, after, edge⟩ := machine.progress phase rfl (project_caller_safe atS safe (ordinary _ atS))
  exact ⟨_, empty_step_iff.mpr (.run running edge)⟩

theorem caller_step {m : Model} {phase : Slot → Slot → Prop}
    {site : Sparse.Place → Prop} {t s t' : Pool} {spawned : List Source.Expr}
    (machine : PhysicalCallerFor m phase
      (fun x => PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool x)) site)
    (caller : AtCaller phase t s) (safe : Finite.Safe m.sourceProgram s)
    (ordinary : ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      AtCaller phase t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, site p → PhaseScheduler.Peer.Policy m p → Unprotected p t.state → Unprotected p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
  obtain ⟨e, running⟩ := Finite.selected_lookup actual
  obtain ⟨a, b, atT, atS, phase⟩ := caller
  cases Option.some.inj (atT.symm.trans running)
  have ready : PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool (b, s.state)) := project_caller_safe atS safe (ordinary _ atS)
  have empty := Finite.empty_of_ready running (machine.progress phase rfl ready) actual
  subst spawned
  cases empty_step_iff.mp actual with
  | run lookup edge =>
    cases Option.some.inj (running.symm.trans lookup)
    rename_i targetNext stateT
    obtain ⟨n, sourceNext, stateS, run, related, rank, frame⟩ := machine.step phase rfl ready edge
    obtain ⟨s', actualSource, nextS, afterS, others⟩ := local_replay run atS rfl
    have nextT := List.getElem?_set_self (index_lt running) (a := targetNext)
    refine ⟨rfl, n, s', actualSource, ⟨_, _, nextT, nextS, ?_⟩, ?_, ?_, ?_⟩
    · simpa only [afterS]
    · simpa only [physicalRank, Concurrent.Pool.replace, nextT, running, Option.map_some, Option.getD_some] using rank
    · intro i apart
      exact ⟨List.getElem?_set_ne apart.symm, others i apart⟩
    · simpa only [afterS]

theorem protected_local_step {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {t s t' : Pool} {eT eS : Source.Expr} {spawned : List Source.Expr}
    (programs : Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Programs m borrow reads)
    (atT : t.threads[0]? = some (.inl eT)) (atS : s.threads[0]? = some (.inl eS))
    (phase : Local m borrow reads (.inl eT, t.state) (.inl eS, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧
      AtCaller (Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Phase m borrow reads) t' s' ∧
      ∀ p, p.location.1 ≠ borrow.location.1 → Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
  obtain ⟨nextT, nextS, stateT, stateS, target, unique, source, paired, frame⟩ :=
    Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.advance programs phase rfl rfl
  have empty := Finite.empty_of_ready atT ⟨_, _, target⟩ actual
  subst spawned
  cases empty_step_iff.mp actual with
  | run found edge =>
    cases Option.some.inj (atT.symm.trans found)
    obtain ⟨rfl, rfl⟩ := unique edge
    exact ⟨rfl, s.replace 0 nextS stateS, empty_step_iff.mpr (.run atS source),
      ⟨_, nextS, List.getElem?_set_self (index_lt atT), List.getElem?_set_self (index_lt atS), paired⟩,
      frame⟩

theorem caller_returns {m : Model} {phase : Slot → Slot → Prop}
    {site : Sparse.Place → Prop} {t s : Pool} {v : Source.Result}
    (machine : PhysicalCallerFor m phase
      (fun x => PoolSafe (Example18.Entry.Scheduled.Step m.sourceProgram) (runtimePool x)) site)
    (caller : AtCaller phase t s) (found : t.threads[0]? = some (.inr v)) :
    s.threads[0]? = some (.inr (.val [])) ∧ Observes m 0 t v s (.val []) := by
  obtain ⟨a, b, atT, atS, phase⟩ := caller
  obtain ⟨value, source, after⟩ := machine.returned phase (Option.some.inj (atT.symm.trans found))
  exact ⟨atS.trans (congrArg some source), value, rfl, fun _ => after⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
