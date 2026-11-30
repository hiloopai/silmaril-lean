module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Close
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Interleaved

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested

open PhaseScheduler (Model)
open PhaseScheduler.Peer (StablePermit)
open Entry (OwnersBelow ReservedRetag)
open Entry.Scheduled.Read (PublicRead)
open Entry.Interleaved.FinitePools (Footprint PeerMachine Permits)
open Callee.Read.Scoped (closed)

/-- Open and reborrow two disjoint singleton blocks in order, using the actual counters and owner maps. -/
theorem acquire_both {m : Model} {outerLoc innerLoc : Location} {outerOld innerOld : Sparse.NumericTag}
    {outerRoot innerRoot : Sparse.Item} {t s : Sparse.State} (world : Parent m t s) (wfT : Source.StateWF t)
    (outerSite : Site m outerLoc outerOld outerRoot t s) (innerSite : Site m innerLoc innerOld innerRoot t s)
    (apart : innerLoc.1 ≠ outerLoc.1) (bounds : OwnersBelow m.owners s.nextTag)
    (outerOpenT outerOpenS outerTagT outerTagS innerOpenT innerOpenS innerTagT innerTagS : List Source.Frame) :
    AcquiresBoth m outerLoc innerLoc outerOld innerOld outerRoot innerRoot t s
      outerOpenT outerOpenS outerTagT outerTagS innerOpenT innerOpenS innerTagT innerTagS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.acquire_both world wfT outerSite innerSite apart bounds
    outerOpenT outerOpenS outerTagT outerTagS innerOpenT innerOpenS innerTagT innerTagS

/-- Start from an already-live outer scope and acquire the inner scope. -/
theorem acquire_inner {m : Model} {outer : Scope} {loc : Location} {old : Sparse.NumericTag}
    {root : Sparse.Item} {t s : Sparse.State} (held : outer.Live m t s)
    (site : Site m loc old root t s) (apart : loc.1 ≠ outer.location.1)
    (bounds : OwnersBelow m.owners s.nextTag) (openT openS tagT tagS : List Source.Frame) :
    AcquiresInner m outer loc old root t s openT openS tagT tagS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.acquire_inner held site apart bounds openT openS tagT tagS

theorem distinct {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Live m outer inner t s) : inner.call ≠ outer.call :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.distinct held

/-- The outer protector has its exact footprint while the inner is live and stays active at the inner close successor. -/
theorem outer_active {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Live m outer inner t s) :
    ReservedRetag t outer.call [outer.old, outer.via] outer.location ∧
    ReservedRetag s outer.call [outer.old, outer.via] outer.location ∧
    strongProtectorActive t.calls (some ⟨outer.call, .strong⟩) = true ∧
    strongProtectorActive s.calls (some ⟨outer.call, .strong⟩) = true ∧
    strongProtectorActive (closed t inner.call).calls (some ⟨outer.call, .strong⟩) = true ∧
    strongProtectorActive (closed s inner.call).calls (some ⟨outer.call, .strong⟩) = true :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.outer_active held

theorem outer_read {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Live m outer inner t s) : ByteRead m outer.location outer.via t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.outer_read held

/-- Invert the physical inner close and recover the live outer frame at the exact successor. -/
theorem close_inner {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Live m outer inner t s) (framesT framesS : List Source.Frame) :
    Protected.Closes (outer.model m) inner.location inner.old inner.via inner.call t s framesT framesS ∧
    outer.Live m (closed t inner.call) (closed s inner.call) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.close_inner held framesT framesS

/-- Execute both implicit reads in LIFO order. Restore the original owner map and certify resumed reads at either site. -/
theorem close_both {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Live m outer inner t s) (innerT innerS outerT outerS : List Source.Frame) :
    Closes m outer inner t s innerT innerS outerT outerS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.close_both held innerT innerS outerT outerS

/-- An independent public read certificate survives both implicit reads and owner erasures. -/
theorem transport_read {m : Model} {outer inner : Scope} {t s : Sparse.State} {p : Sparse.Place}
    (held : Live m outer inner t s) (apartInner : p.location.1 ≠ inner.location.1)
    (apartOuter : p.location.1 ≠ outer.location.1)
    (read : PublicRead m.view (inner.model (outer.model m)).owners m.loc t s p) :
    PublicRead m.view m.owners m.loc (closed (closed t inner.call) outer.call)
      (closed (closed s inner.call) outer.call) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.transport_read held apartInner apartOuter read

/-- Match each actual disjoint peer step while both protectors are live. -/
theorem match_peer {m : Model} {outer inner : Scope} {footprint : Footprint} {t s t' : Sparse.State}
    {peerRel : Footprint → Thread → Thread → Prop} {e : Source.Expr} {source next : Thread}
    (machine : PeerMachine m peerRel) (held : Live m outer inner t s)
    (related : peerRel footprint (.inl e) source) (permitT : Permits footprint t) (permitS : Permits footprint s)
    (policy : ∀ p ∈ footprint, PeerSite m outer inner p)
    (actual : Entry.Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', Concurrent.LocalSteps (Entry.Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      peerRel footprint next nextS ∧ Live m outer inner t' s' ∧ Permits footprint t' ∧ Permits footprint s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.match_peer machine held related permitT permitS policy actual

/-- Select a real peer store with both protectors live, then close in LIFO order and return a related read. -/
theorem peer_then_closes_and_copies {m : Model} {outer inner : Scope} {t s : Sparse.State}
    {p : Sparse.Place} {v w : Sparse.Scalar} {tag : Sparse.NumericTag}
    (held : Live m outer inner t s) (site : PeerSite m outer inner p) (values : m.scalarRel v w)
    (permitT : StablePermit p t) (permitS : StablePermit p s) (path : tag = inner.old ∨ tag = inner.via)
    (peerRest : Source.Expr) :
    PeerThenClosesAndCopies m outer inner t s p v w peerRest tag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested.peer_then_closes_and_copies held site values permitT permitS path peerRest

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested
