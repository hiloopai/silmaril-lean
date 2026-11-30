module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected
open Example18.Callee.Read.Scoped.Protected.Nested (Scope PeerSite)
open Example18.Entry.Interleaved.FinitePools (Footprint Permits PeerMachine PeerEffect)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (Separate)
open OpenCall (overwrite)

theorem overwrite_live {m : Model} {outer inner : Scope} {t s : Sparse.State} {p : Sparse.Place}
    {v w oldT oldS : Sparse.Scalar} (held : Nested.Live m outer inner t s)
    (site : PeerSite m outer inner p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS) :
    Nested.Live m outer inner (overwrite t p.location v) (overwrite s p.location w) := by
  let sep := site.caller
  have extended : Separate (outer.model m) p :=
    ⟨sep.pointerBlock, sep.protectedBlock, fun privateAt =>
      (private_or_site privateAt).elim sep.publicByte (fun eq => site.outerBlock (congrArg Prod.fst eq))⟩
  exact ⟨Callee.Read.Scoped.Protected.overwrite_live held.innerLive extended site.innerBlock values atT atS,
    Callee.Read.Scoped.Protected.overwrite_live (t := closed t inner.call) (s := closed s inner.call)
      held.outerAfter sep site.outerBlock values atT atS, held.disjoint⟩

theorem match_peer {m : Model} {outer inner : Scope} {footprint : Footprint} {t s t' : Sparse.State}
    {peerRel : Footprint → Thread → Thread → Prop} {e : Source.Expr} {source next : Thread}
    (machine : PeerMachine m peerRel) (held : Nested.Live m outer inner t s)
    (related : peerRel footprint (.inl e) source) (permitT : Permits footprint t) (permitS : Permits footprint s)
    (policy : ∀ p ∈ footprint, PeerSite m outer inner p)
    (actual : Entry.Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', Concurrent.LocalSteps (Entry.Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      peerRel footprint next nextS ∧ Nested.Live m outer inner t' s' ∧ Permits footprint t' ∧ Permits footprint s' := by
  obtain ⟨nextS, s', run, after, effect⟩ := machine.step related permitT permitS actual
  have permits := Entry.Interleaved.FinitePools.effect_own effect permitT permitS
  refine ⟨nextS, s', run, after, ?_, permits⟩
  cases effect with
  | idle => exact held
  | @store v w p member values =>
    obtain ⟨_, atT⟩ := (permitT p member).allocated
    obtain ⟨_, atS⟩ := (permitS p member).allocated
    exact overwrite_live held (policy p member) values atT atS

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested
