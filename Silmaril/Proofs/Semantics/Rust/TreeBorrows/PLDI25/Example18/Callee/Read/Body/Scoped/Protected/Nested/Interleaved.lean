module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Close
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected
open Example18.Callee.Read.Scoped.Protected.Nested (Scope PeerSite PeerThenClosesAndCopies)
open Example18.Entry.Interleaved.FinitePools (pool)
open Concurrent (PoolSteps)
open OpenCall (Program overwrite seq)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (StablePermit)

private theorem run {program : Program} {outer inner : Scope} {t : Sparse.State} {p : Sparse.Place}
    {v a : Sparse.Scalar} {peerRest : Source.Expr} {tag : Sparse.NumericTag} (permit : StablePermit p t)
    (closeInner : Entry.Scheduled.Step program (overwrite t p.location v)
      (seq (.endCall (.val [.callId inner.call])) (closeThenCopy outer.call inner.location tag))
      (.inl (seq (.val [.poison]) (closeThenCopy outer.call inner.location tag)))
      (closed (overwrite t p.location v) inner.call))
    (closeOuter : Entry.Scheduled.Step program (closed (overwrite t p.location v) inner.call)
      (closeThenCopy outer.call inner.location tag)
      (.inl (seq (.val [.poison]) (.copy (.place (bytePlace inner.location tag)))))
      (closed (closed (overwrite t p.location v) inner.call) outer.call))
    (copy : Entry.Scheduled.Step program (closed (closed (overwrite t p.location v) inner.call) outer.call)
      (.copy (.place (bytePlace inner.location tag))) (.inr (.val [a]))
      (closed (closed (overwrite t p.location v) inner.call) outer.call)) :
    PoolSteps (Entry.Scheduled.Step program)
      (pool (.inl (seq (.endCall (.val [.callId inner.call])) (closeThenCopy outer.call inner.location tag)), t)
        [.inl (seq (Callee.store p v) peerRest)]) [1, 0, 0, 0, 0, 0]
      (pool (.inr (.val [a]), closed (closed (overwrite t p.location v) inner.call) outer.call)
        [.inl (seq (.val [.poison]) peerRest)]) := by
  let afterInner := closed (overwrite t p.location v) inner.call
  let afterOuter := closed afterInner outer.call
  have store := PhaseScheduler.Peer.store_step (program := program) v peerRest permit.toPermit
  have physical := (Entry.Scheduled.activation_step_iff ⟨_, _, store⟩).mpr store
  have discardInner := (Scoped.checked [] (Callee.Read.Body.bind_head (program := program) (s := afterInner)
    (v := .poison) (binder := none) (body := closeThenCopy outer.call inner.location tag))).1
  have discardOuter := (Scoped.checked [] (Callee.Read.Body.bind_head (program := program) (s := afterOuter)
    (v := .poison) (binder := none) (body := .copy (.place (bytePlace inner.location tag))))).1
  exact .cons (.run (i := 1) rfl physical)
    (.cons (.run (i := 0) rfl closeInner) (.cons (.run (i := 0) rfl discardInner)
      (.cons (.run (i := 0) rfl closeOuter) (.cons (.run (i := 0) rfl discardOuter)
        (.cons (.run (i := 0) rfl copy) .refl)))))

theorem peer_then_closes_and_copies {m : Model} {outer inner : Scope} {t s : Sparse.State}
    {p : Sparse.Place} {v w : Sparse.Scalar} {tag : Sparse.NumericTag}
    (held : Nested.Live m outer inner t s) (site : PeerSite m outer inner p) (values : m.scalarRel v w)
    (permitT : StablePermit p t) (permitS : StablePermit p s) (path : tag = inner.old ∨ tag = inner.via)
    (peerRest : Source.Expr) :
    PeerThenClosesAndCopies m outer inner t s p v w peerRest tag := by
  obtain ⟨_, atT⟩ := permitT.allocated
  obtain ⟨_, atS⟩ := permitS.allocated
  have written := overwrite_live held site values atT atS
  let copyExpr : Source.Expr := .copy (.place (bytePlace inner.location tag))
  let innerFrames : List Source.Frame := [.letRhs none (closeThenCopy outer.call inner.location tag)]
  let outerFrames : List Source.Frame := [.letRhs none copyExpr]
  obtain ⟨⟨innerT, _, innerS, _, _, _, _⟩, ⟨outerT, _, outerS, parent, _, _, releasedOuter⟩,
      releasedInner, _, read, _⟩ := close_both written innerFrames innerFrames outerFrames outerFrames
  obtain ⟨a, b, related, copyT, _, copyS⟩ := Callee.Read.Scoped.Protected.copy_byte (read tag path) [] []
  exact ⟨a, b, related, run permitT innerT outerT copyT, run permitS innerS outerS copyS,
    parent, releasedInner, releasedOuter⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested
