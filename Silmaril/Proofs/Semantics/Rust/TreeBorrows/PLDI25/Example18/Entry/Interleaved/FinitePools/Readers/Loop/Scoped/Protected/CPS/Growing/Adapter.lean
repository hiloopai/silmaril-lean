module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Finite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
  (AtCaller caller_step caller_progress caller_returns caller_at_birth)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (Keeps Unprotected StablePermit)
open PhaseScheduler.Peer.Adapter (Observes physicalRank)
open OpenCall (overwrite)

theorem of_fixed {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {fs : List Footprint} {t s : Pool}
    (related : Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Related m plan reads spin v w fs t s) :
    (∃ n, AtPrefix m plan reads (n + 1) t s) ∨ At m plan reads t s := by
  obtain ⟨a, b, atT, atS, _, before | ⟨phase, _⟩⟩ := related
  · obtain ⟨n, prefixPair⟩ := before
    exact .inl ⟨n, a, b, atT, atS, prefixPair⟩
  · exact .inr ⟨a, b, atT, atS, phase⟩

theorem at_handoff {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    (remaining : AtPrefix m plan reads 0 t s) : At m plan reads t s := by
  obtain ⟨a, b, atT, atS, ⟨left, right, phase⟩⟩ := remaining
  cases left
  cases right
  exact ⟨_, _, atT, atS, phase⟩

theorem activation {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    (frame : Frame m plan reads [] [] t.state s.state)
    (atT : t.threads[0]? = some (asThread m.restFT))
    (atS : s.threads[0]? = some (asThread m.restFS)) :
    At m plan reads t s :=
  ⟨_, _, atT, atS, .inr (.copy frame.ready)⟩

theorem progress {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool} {e : Source.Expr}
    (programs : Programs m plan reads) (caller : At m plan reads t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (ordinary : OrdinaryReplay m s)
    (running : t.threads[0]? = some (.inl e)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' :=
  caller_progress (Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.physical_caller programs) caller safe ordinary running

theorem step {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s t' : Pool}
    {spawned : List Source.Expr} (programs : Programs m plan reads) (caller : At m plan reads t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (ordinary : OrdinaryReplay m s)
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Fork.Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      At m plan reads t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, Away plan p → PhaseScheduler.Peer.Policy m p → Unprotected p t.state → Unprotected p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state :=
  caller_step (Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.physical_caller programs) caller safe ordinary actual

theorem local_progress {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    {eT eS : Source.Expr} (programs : Programs m plan reads)
    (atT : t.threads[0]? = some (.inl eT))
    (localPhase : Local m plan reads (.inl eT, t.state) (.inl eS, s.state)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' := by
  obtain ⟨_, _, _, _, target, _⟩ :=
    Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.advance programs localPhase rfl rfl
  exact ⟨_, Fork.empty_step_iff.mpr (.run atT target)⟩

/-- Before activation the checked CPS phase already provides both enabled
steps, so this case needs neither a replay condition nor pool safety. -/
theorem local_step {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s t' : Pool}
    {eT eS : Source.Expr} {spawned : List Source.Expr} (programs : Programs m plan reads)
    (atT : t.threads[0]? = some (.inl eT)) (atS : s.threads[0]? = some (.inl eS))
    (localPhase : Local m plan reads (.inl eT, t.state) (.inl eS, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧ At m plan reads t' s' ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, Away plan p → Keeps p t.state t'.state ∧ Keeps p s.state s'.state := by
  obtain ⟨nextT, nextS, stateT, stateS, target, unique, source, after, keep⟩ :=
    Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.advance programs localPhase rfl rfl
  have empty := Fork.Finite.empty_of_ready atT ⟨_, _, target⟩ actual
  subst spawned
  cases Fork.empty_step_iff.mp actual with
  | run found edge =>
    cases Option.some.inj (atT.symm.trans found)
    obtain ⟨rfl, rfl⟩ := unique edge
    exact ⟨rfl, s.replace 0 nextS stateS, Fork.empty_step_iff.mpr (.run atS source),
      ⟨_, _, List.getElem?_set_self (List.getElem?_eq_some_iff.mp atT).1,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp atS).1, after⟩,
      fun _ other => ⟨List.getElem?_set_ne other.symm, List.getElem?_set_ne other.symm⟩,
      keep⟩

theorem returns_observed {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    {v : Source.Result} (programs : Programs m plan reads) (caller : At m plan reads t s)
    (found : t.threads[0]? = some (.inr v)) :
    s.threads[0]? = some (.inr (.val [])) ∧ Observes m 0 t v s (.val []) :=
  caller_returns (Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.physical_caller programs) caller found

theorem peer_overwrite {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar} (programs : Programs m plan reads)
    (caller : At m plan reads t s) (apart : Away plan p) (policy : PhaseScheduler.Peer.Policy m p)
    (values : m.scalarRel v w) (atT : t.state.heap p.location = some oldT)
    (atS : s.state.heap p.location = some oldS) :
    At m plan reads { t with state := overwrite t.state p.location v } { s with state := overwrite s.state p.location w } := by
  obtain ⟨a, b, foundT, foundS, phase⟩ := caller
  exact ⟨a, b, foundT, foundS, (Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.physical_caller programs).overwrite apart policy values atT atS phase⟩

theorem peer_effect {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s t' s' : Pool} {fp : Footprint} (programs : Programs m plan reads) (caller : At m plan reads t s)
    (lookupT : t'.threads[0]? = t.threads[0]?) (lookupS : s'.threads[0]? = s.threads[0]?)
    (allowed : ∀ p ∈ fp, Away plan p ∧ PhaseScheduler.Peer.Policy m p)
    (permitT : Permits fp t.state) (permitS : Permits fp s.state)
    (actual : PeerEffect m.scalarRel fp t.state s.state t'.state s'.state) :
    At m plan reads t' s' := by
  have preserves (a b : Pool) (atA : a.threads[0]? = t'.threads[0]?) (atB : b.threads[0]? = s'.threads[0]?)
      (stateA : a.state = t'.state) (stateB : b.state = s'.state) (phase : At m plan reads a b) :
      At m plan reads t' s' := by
    obtain ⟨x, y, foundT, foundS, phase⟩ := phase
    exact ⟨x, y, atA.symm.trans foundT, atB.symm.trans foundS, by simpa only [stateA, stateB] using phase⟩
  rcases t with ⟨threadsT, stateT⟩
  rcases s with ⟨threadsS, stateS⟩
  rcases t' with ⟨threadsT', stateT'⟩
  rcases s' with ⟨threadsS', stateS'⟩
  change PeerEffect m.scalarRel fp stateT stateS stateT' stateS' at actual
  cases actual with
  | idle => exact preserves _ _ lookupT.symm lookupS.symm rfl rfl caller
  | @store v w p member values =>
    obtain ⟨_, beforeT⟩ := (permitT p member).allocated
    obtain ⟨_, beforeS⟩ := (permitS p member).allocated
    obtain ⟨apart, policy⟩ := allowed p member
    have overwritten := peer_overwrite programs caller apart policy values beforeT beforeS
    exact preserves ⟨threadsT, overwrite stateT p.location v⟩ ⟨threadsS, overwrite stateS p.location w⟩
      lookupT.symm lookupS.symm rfl rfl overwritten

theorem peer_append {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    (caller : At m plan reads t s) (jT jS : Nat) (nextT nextS : Thread) (spawnedT spawnedS : List Source.Expr) :
    At m plan reads (Fork.replaceAndAppend t (jT + 1) nextT t.state spawnedT)
      (Fork.replaceAndAppend s (jS + 1) nextS s.state spawnedS) := by
  obtain ⟨a, b, atT, atS, pair⟩ := caller
  have lookup (pool : Pool) (j : Nat) (next current : Thread) (children : List Source.Expr)
      (found : pool.threads[0]? = some current) :
      (Fork.replaceAndAppend pool (j + 1) next pool.state children).threads[0]? = some current := by
    have inBounds := (List.getElem?_eq_some_iff.mp found).1
    rw [Fork.replaceAndAppend, Concurrent.Pool.replace, List.getElem?_append_left (by simpa using inBounds),
      List.getElem?_set_ne (Nat.succ_ne_zero j)]
    exact found
  exact ⟨a, b, lookup t jT nextT a spawnedT atT, lookup s jS nextS b spawnedS atS, pair⟩

theorem peer_birth {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {program : OpenCall.Program}
    {t s t' s' : Pool} {j : Nat} {child : Fork.Family.Plan}
    (caller : At m plan reads t s) (birth : Fork.Family.Birth program (j + 1) child t s t' s') :
    At m plan reads t' s' :=
  caller_at_birth caller birth

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
