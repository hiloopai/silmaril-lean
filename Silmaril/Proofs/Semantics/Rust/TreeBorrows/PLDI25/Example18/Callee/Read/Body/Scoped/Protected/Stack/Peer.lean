module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Facts
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected.Nested (Scope acquiredState)
open Example18.Callee.Read.Scoped.Protected.Stack
open Example18.Entry.Interleaved.FinitePools (Footprint Permits PeerMachine)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (Separate StablePermit)
open OpenCall (overwrite)

theorem overwrite_held {m : Model} {scopes : List Scope} {t s : Sparse.State} {p : Sparse.Place}
    {v w oldT oldS : Sparse.Scalar} (held : Held m scopes t s)
    (site : PeerSite m scopes p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS) :
    Held m scopes (overwrite t p.location v) (overwrite s p.location w) := by
  induction held with
  | nil world wf below =>
    exact .nil (PhaseScheduler.Peer.overwrite_world site.caller values atT atS world)
      (OpenCall.overwrite_wf wf atT) below
  | @cons top outer t s live apart _ ih =>
    let sep := site.caller
    have tailSite : PeerSite m outer p := ⟨sep, fun scope mem => site.away scope (List.mem_cons_of_mem _ mem)⟩
    have extended : Separate (model m outer) p :=
      ⟨sep.pointerBlock, sep.protectedBlock, public_after sep.publicByte tailSite.away⟩
    have newLive := Callee.Read.Scoped.Protected.overwrite_live live extended (site.away top (by simp)) values atT atS
    exact .cons newLive apart (ih tailSite atT atS)

theorem match_peer {m : Model} {scopes : List Scope} {footprint : Footprint} {t s t' : Sparse.State}
    {peerRel : Footprint → Thread → Thread → Prop} {e : Source.Expr} {source next : Thread}
    (machine : PeerMachine m peerRel) (held : Held m scopes t s)
    (related : peerRel footprint (.inl e) source) (permitT : Permits footprint t) (permitS : Permits footprint s)
    (policy : ∀ p ∈ footprint, PeerSite m scopes p)
    (actual : Entry.Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', Concurrent.LocalSteps (Entry.Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      peerRel footprint next nextS ∧ Held m scopes t' s' ∧ Permits footprint t' ∧ Permits footprint s' := by
  obtain ⟨nextS, s', run, after, effect⟩ := machine.step related permitT permitS actual
  have permits := Entry.Interleaved.FinitePools.effect_own effect permitT permitS
  refine ⟨nextS, s', run, after, ?_, permits⟩
  cases effect with
  | idle => exact held
  | @store v w p member values =>
    obtain ⟨_, atT⟩ := (permitT p member).allocated
    obtain ⟨_, atS⟩ := (permitS p member).allocated
    exact overwrite_held held (policy p member) values atT atS

theorem permit_push {s : Sparse.State} {p : Sparse.Place} {scope : Scope}
    (apart : p.location.1 ≠ scope.location.1) (permit : StablePermit p s) :
    StablePermit p (acquiredState scope s) :=
  Callee.Read.Scoped.Protected.peer_retag apart (Callee.Read.Scoped.peer_opened permit)

theorem permit_pop {s : Sparse.State} {p : Sparse.Place} (call : CallId) (permit : StablePermit p s) :
    StablePermit p (closed s call) :=
  Callee.Read.Scoped.peer_closed permit

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack
