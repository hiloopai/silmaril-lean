module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Push
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Pop
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Pending
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Trace

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack

open PhaseScheduler (Model)
open PhaseScheduler.Peer (Separate StablePermit)
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected.Nested (Scope acquiredState)
open Entry (OwnersBelow ReservedRetag)
open Entry.Scheduled.Read (PublicRead)
open Entry.Interleaved.FinitePools (Footprint PeerMachine Permits)
open OpenCall (overwrite)

/-- The current state carries the parent world with the full stack owner map. -/
theorem world {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s) :
    Parent (model m scopes) t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.world
    held

theorem target_wf {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s) :
    Source.StateWF t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.target_wf
    held

/-- The current numeric counter bounds all the scoped owner paths. -/
theorem bounds {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s) :
    OwnersBelow (model m scopes).owners s.nextTag :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.bounds
    held

/-- Every member has its exact footprint and a live call in both current states. -/
theorem frame_at {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s)
    {scope : Scope} (member : scope ∈ scopes) :
    ReservedRetag t scope.call [scope.old, scope.via] scope.location ∧
    ReservedRetag s scope.call [scope.old, scope.via] scope.location ∧
    scope.call ∈ t.calls ∧ scope.call ∈ s.calls :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.frame_at
    held member

theorem of_one {m : Model} {scope : Scope} {t s : Sparse.State}
    (held : scope.Live m t s) (below : OwnersBelow m.owners s.nextTag) : Held m [scope] t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.of_one
    held below

/-- Use the checked two-scope frame as a stack of depth two. -/
theorem of_two {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Example18.Callee.Read.Scoped.Protected.Nested.Live m outer inner t s)
    (below : OwnersBelow m.owners s.nextTag) : Held m [inner, outer] t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.of_two
    held below

theorem to_two {m : Model} {outer inner : Scope} {t s : Sparse.State} (held : Held m [inner, outer] t s) :
    Example18.Callee.Read.Scoped.Protected.Nested.Live m outer inner t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.to_two
    held

/-- Open and retag the new disjoint site using the actual fresh IDs. -/
theorem push {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s)
    {loc : Location} {old : Sparse.NumericTag} {root : Sparse.Item} (site : Site m loc old root t s)
    (away : Away loc.1 scopes) (openT openS retagT retagS : List Source.Frame) :
    Pushes m scopes loc old root t s openT openS retagT retagS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.push
    held site away openT openS retagT retagS

/-- Run the physical open and retain the pre-retag stack. -/
theorem open_pending {m : Model} {scopes : List Scope} {site : Reborrow} {t s : Sparse.State}
    (held : Held m scopes t s) (admitted : site.Admitted m t s) (apart : Away site.location.1 scopes)
    (framesT framesS : List Source.Frame) : OpensPending m scopes site t s framesT framesS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.open_pending
    held admitted apart framesT framesS

/-- Run the physical retag from the pending scope. -/
theorem retag_pending {m : Model} {scopes : List Scope} {site : Reborrow} {call : CallId}
    {t s : Sparse.State} (pending : Pending m scopes site call t s) (framesT framesS : List Source.Frame) :
    RetagsPending m scopes site call t s framesT framesS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.retag_pending
    pending framesT framesS

/-- A certified peer overwrite can occur between opening and retagging. -/
theorem overwrite_pending {m : Model} {scopes : List Scope} {site : Reborrow} {call : CallId}
    {t s : Sparse.State} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (pending : Pending m scopes site call t s) (peer : PeerSite m scopes p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS) :
    Pending m scopes site call (overwrite t p.location v) (overwrite s p.location w) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.overwrite_pending
    pending peer values atT atS

/-- Match the actual top close and recover the rest of the stack at its exact successor. -/
theorem pop {m : Model} {top : Scope} {outer : List Scope} {t s : Sparse.State} (held : Held m (top :: outer) t s)
    (framesT framesS : List Source.Frame) : Pops m top outer t s framesT framesS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.pop
    held framesT framesS

/-- Run all implicit close reads in order and restore the initial owner map. -/
theorem unwind {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s)
    (restT restS : Source.Expr) : Unwinds m scopes t s restT restS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.unwind
    held restT restS

/-- Carry an independent public read certificate through every close. -/
theorem transport_read {m : Model} {scopes : List Scope} {t s : Sparse.State} {p : Sparse.Place}
    (held : Held m scopes t s) (away : Away p.location.1 scopes)
    (read : PublicRead m.view (model m scopes).owners m.loc t s p) :
    PublicRead m.view m.owners m.loc (unwindState t scopes) (unwindState s scopes) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.transport_read
    held away read

/-- Both retained top tags support resumed copies after the full unwind. -/
theorem resumed_top {m : Model} {top : Scope} {outer : List Scope} {t s : Sparse.State}
    {tag : Sparse.NumericTag} (held : Held m (top :: outer) t s) (path : tag = top.old ∨ tag = top.via) :
    ByteRead m top.location tag (unwindState t (top :: outer)) (unwindState s (top :: outer)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.resumed_top
    held path

/-- Frame every live protector across a paired disjoint overwrite. -/
theorem overwrite_held {m : Model} {scopes : List Scope} {t s : Sparse.State} {p : Sparse.Place}
    {v w oldT oldS : Sparse.Scalar} (held : Held m scopes t s)
    (site : PeerSite m scopes p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS) :
    Held m scopes (overwrite t p.location v) (overwrite s p.location w) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.overwrite_held
    held site values atT atS

/-- Match an actual certified peer edge while an arbitrary stack is live. -/
theorem match_peer {m : Model} {scopes : List Scope} {footprint : Footprint} {t s t' : Sparse.State}
    {peerRel : Footprint → Thread → Thread → Prop} {e : Source.Expr} {source next : Thread}
    (machine : PeerMachine m peerRel) (held : Held m scopes t s)
    (related : peerRel footprint (.inl e) source) (permitT : Permits footprint t) (permitS : Permits footprint s)
    (policy : ∀ p ∈ footprint, PeerSite m scopes p)
    (actual : Entry.Scheduled.Step m.targetProgram t e next t') :
    ∃ nextS s', Concurrent.LocalSteps (Entry.Scheduled.Step m.sourceProgram) 1 source s nextS s' ∧
      peerRel footprint next nextS ∧ Held m scopes t' s' ∧ Permits footprint t' ∧ Permits footprint s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.match_peer
    machine held related permitT permitS policy actual

theorem permit_push {s : Sparse.State} {p : Sparse.Place} {scope : Scope}
    (apart : p.location.1 ≠ scope.location.1) (permit : StablePermit p s) :
    StablePermit p (acquiredState scope s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.permit_push
    apart permit

theorem permit_pop {s : Sparse.State} {p : Sparse.Place} (call : CallId) (permit : StablePermit p s) :
    StablePermit p (closed s call) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.permit_pop
    call permit

/-- Check three physical opens and retags, a selected peer store and all three closes. -/
theorem three_scopes {m : Model} {t s : Sparse.State} (held : Held m [] t s)
    {first second third : Reborrow} (site1 : first.Admitted m t s) (site2 : second.Admitted m t s)
    (site3 : third.Admitted m t s)
    (apart2 : second.location.1 ≠ first.location.1)
    (apart3 : third.location.1 ≠ second.location.1 ∧ third.location.1 ≠ first.location.1)
    {p : Sparse.Place} {v w : Sparse.Scalar} (sep : Separate m p)
    (peerApart : p.location.1 ≠ first.location.1 ∧ p.location.1 ≠ second.location.1 ∧ p.location.1 ≠ third.location.1)
    (values : m.scalarRel v w) (permitT : StablePermit p t) (permitS : StablePermit p s) :
    ThreeScopes m t s first second third p v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack.three_scopes
    held site1 site2 site3 apart2 apart3 sep peerApart values permitT permitS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack
