module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.CallerEntry
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Bridge
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Handoff

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model Slot runtimePool)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter (physicalRank)
open Concurrent (LocalSteps PoolSafe Reducible)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS (ScopeSite ScopePrograms Away)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational (CallerEffect)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (entry_match_separate caller_step_other)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge (local_replay slot_zero_length)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree

theorem phase_step_effect {m : Model} {reads : Sparse.Place → Prop} {names : Helpers} {plan : List ScopeSite}
    {t s : Slot} {e : Source.Expr} {next : Thread} {t' : Sparse.State}
    (scopes : ScopePrograms m plan reads)
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (phase : Phase m plan reads names t s) (running : t.1 = .inl e)
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
    (actual : Scheduled.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', LocalSteps (Scheduled.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m plan reads names (next, t') (peer, s') ∧
      (n = 0 → Callee.rank next < Callee.rank t.1) ∧ CallerEffect m (Away plan) t.2 s.2 t' s' := by
  rcases phase with localPhase | tail
  · obtain ⟨_, atS⟩ := Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.source_running localPhase
    obtain ⟨_, _, _, _, _, unique, source, linked, keep⟩ := Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.advance_using scopes localPhase running atS
    obtain ⟨rfl, rfl⟩ := unique actual
    exact ⟨1, _, _, atS.symm ▸ .cons source .refl, linked, nofun, .inl (fun p away _ _ _ => keep p away)⟩
  · let programs := tail_programs tables entry separate zero
    have readyG {body} (found : s.1 = .inl (seq body m.restGS)) :
        Reducible (Scheduled.Step m.sourceProgram) s.2 (seq body m.restGS) :=
      safe .refl (i := 0) (congrArg some found)
    have ready := Readers.store_ready safe
    have progress := Readers.progress programs tail running ready (fun found => readyG found)
    obtain ⟨n, peer, s', run, after, rank, effect⟩ := Readers.match_step_using
      (effect := CallerEffect m (Away plan)) programs
      (fun keep => .inl (fun p _ sep pt ps => keep p sep pt.unprotected ps.unprotected)) (fun _ never => never.elim)
      (fun held pending ready => by
        obtain ⟨a, b, u, v, stepT, unique, stepS, next, after, effect⟩ :=
          advance_effect tables entry separate held pending ready
        exact ⟨a, b, u, v, stepT, unique, stepS, next, after, .inr effect⟩)
      tail running ready (fun found => readyG found) ((Scheduled.activation_step_iff progress).mp actual)
    exact ⟨n, peer, s', lift_local run, .inr after, rank, effect⟩

theorem caller_move {m : Model} {reads : Sparse.Place → Prop} {names : Helpers} {plan : List ScopeSite}
    {t s t' : Pool} {spawned : List Source.Expr}
    (scopes : ScopePrograms m plan reads)
    (tables : Tables m.targetProgram m.sourceProgram names reads m.allowed m.scalarRel)
    (entry : EntryBodies m.targetProgram m.sourceProgram names m.argGT m.argGS reads m.allowed m.scalarRel)
    (separate : ∀ p, m.allowed p → Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (position : Spin.Tree.Caller.At (Spin.Tree.EntryPosition m (Phase m plan reads names)) t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Fork.Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      Spin.Tree.Caller.At (Spin.Tree.EntryPosition m (Phase m plan reads names)) t' s' ∧
      s'.threads.length = s.threads.length ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      CallerEffect m (Away plan) t.state s.state t'.state s'.state := by
  obtain ⟨a, b, atT, atS, paired⟩ := position
  cases paired with
  | entry pre =>
    obtain ⟨empty, s', source, after, _, keeps⟩ := entry_match_separate atT atS pre actual
    exact ⟨empty, 1, s', .cons source .refl, after, (caller_step_other source).1, nofun,
      .inl (fun p _ sep pt ps => keeps p sep pt ps)⟩
  | phase phase =>
    obtain ⟨e, running⟩ := Fork.Finite.selected_lookup actual
    cases Option.some.inj (atT.symm.trans running)
    have ready : PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool (b, s.state)) :=
      ProtectedBridge.project_caller_safe atS safe (phase_replay_no_fork scopes tables entry phase)
    have progress := (Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.caller_using scopes (tail_caller tables entry separate zero)).progress phase rfl ready
    have empty := Fork.Finite.empty_of_ready running progress actual
    subst spawned
    cases Fork.empty_step_iff.mp actual with
    | run lookup edge =>
      cases Option.some.inj (running.symm.trans lookup)
      rename_i nextT stateT
      obtain ⟨n, nextS, stateS, run, related, rank, effect⟩ :=
        phase_step_effect scopes tables entry separate zero phase rfl ready edge
      obtain ⟨s', source, found, state, others⟩ := local_replay run atS rfl
      have after := List.getElem?_set_self (List.getElem?_eq_some_iff.mp atT).1 (a := nextT)
      exact ⟨rfl, n, s', source, ⟨_, _, after, found, .phase (by simpa only [Concurrent.Pool.replace, state] using related)⟩,
        slot_zero_length atS found others,
        by simpa only [physicalRank, Concurrent.Pool.replace, after, running, Option.map_some, Option.getD_some] using rank,
        by simpa only [Concurrent.Pool.replace, state] using effect⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
