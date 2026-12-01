module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Adapter

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
open Callee.Read.Scoped.Protected.Nested (Scope)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (StablePermit)
open OpenCall (Program overwrite seq)

private def peerRest (p : Sparse.Place) (value : Sparse.Scalar) : Source.Expr :=
  seq (Callee.store p value) (.val [])

private def spawnMain (e : Source.Expr) (s : Sparse.State) (p : Sparse.Place) (v : Sparse.Scalar) : Pool :=
  pool (.inl e, s) [.inl (seq (.fork (.val [])) (peerRest p v))]

private def born (e : Source.Expr) (s : Sparse.State) (p : Sparse.Place) (v : Sparse.Scalar) : Pool :=
  Fork.replaceAndAppend (spawnMain e s p v) 1 (.inl (seq (.val [.poison]) (peerRest p v))) s [.val []]

private def written (e : Source.Expr) (s : Sparse.State) (p : Sparse.Place) (v : Sparse.Scalar) : Pool :=
  pool (.inl e, overwrite s p.location v) [.inl (seq (.val [.poison]) (.val [])), .inr (.val [])]

private theorem spawn_peer {program : Program} (e : Source.Expr) (s : Sparse.State) (p : Sparse.Place) (v : Sparse.Scalar) :
    Fork.Step program (spawnMain e s p v) 1 [.val []] (born e s p v) :=
  .run rfl ⟨[.letRhs none (peerRest p v)], _, _, rfl, rfl, .fork⟩

private theorem write_peer {program : Program} {e : Source.Expr} {s : Sparse.State} {p : Sparse.Place}
    (v : Sparse.Scalar) (permit : StablePermit p s) :
    Fork.Finite.Steps program (born e s p v) [1, 1] (written e s p v) := by
  have discard := (Callee.Read.Scoped.checked [] (Callee.Read.Body.bind_head (program := program)
    (s := s) (v := .poison) (binder := none) (body := peerRest p v))).1
  have write := PhaseScheduler.Peer.store_step (program := program) v (.val []) permit.toPermit
  have actual := (Scheduled.activation_step_iff ⟨_, _, write⟩).mpr write
  exact .cons (Fork.empty_step_iff.mpr (.run (i := 1) rfl discard))
    (.cons (Fork.empty_step_iff.mpr (.run (i := 1) rfl actual)) .refl)

theorem three_scope_peer_close {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {inner middle outer : Scope} {t s : Sparse.State} {p : Sparse.Place} {v w : Sparse.Scalar}
    (programs : Programs m plan reads) (frame : Frame m plan reads [inner, middle, outer] [] t s)
    (apart : Away plan p) (policy : PhaseScheduler.Peer.Policy m p) (values : m.scalarRel v w)
    (permitT : StablePermit p t) (permitS : StablePermit p s) :
    ThreeScopePeerClose m plan reads inner middle outer t s p v w := by
  let closeT := Source.fill (frames [middle, outer] m.restFT) (closeWith (.val [.callId inner.call]))
  let closeS := Source.fill (frames [middle, outer] m.restFS) (closeWith (.val [.callId inner.call]))
  have before : At m plan reads (spawnMain closeT t p v) (spawnMain closeS s p w) :=
    ⟨_, _, rfl, rfl, .inl (.closing frame)⟩
  have atBirth : At m plan reads (born closeT t p v) (born closeS s p w) :=
    peer_append before 0 0 _ _ [.val []] [.val []]
  have ownT : Permits [p] (born closeT t p v).state := by
    intro q member
    have eq : q = p := List.mem_singleton.mp member
    subst q
    exact permitT
  have ownS : Permits [p] (born closeS s p w).state := by
    intro q member
    have eq : q = p := List.mem_singleton.mp member
    subst q
    exact permitS
  have effect : PeerEffect m.scalarRel [p] (born closeT t p v).state (born closeS s p w).state
      (written closeT t p v).state (written closeS s p w).state :=
    .store (p := p) (by simp) values
  have afterWrite : At m plan reads (written closeT t p v) (written closeS s p w) :=
    peer_effect programs atBirth rfl rfl (fun q member => by
      have eq : q = p := List.mem_singleton.mp member
      subst q
      exact ⟨apart, policy⟩)
      ownT ownS effect
  obtain ⟨_, atT⟩ := permitT.allocated
  obtain ⟨_, atS⟩ := permitS.allocated
  have held := overwrite_frame frame policy.toSeparate apart values atT atS
  have closing : Local m plan reads (.inl closeT, (written closeT t p v).state) (.inl closeS, (written closeS s p w).state) :=
    .closing held
  obtain ⟨nextT, actual⟩ := local_progress programs (t := written closeT t p v) (s := written closeS s p w) rfl closing
  obtain ⟨_, nextS, actualS, related, keeps, _⟩ := local_step programs rfl rfl closing actual
  refine ⟨spawnMain closeT t p v, spawnMain closeS s p w, born closeT t p v, born closeS s p w,
    written closeT t p v, written closeS s p w, nextT, nextS, rfl, rfl, rfl, rfl,
    spawn_peer closeT t p v, spawn_peer closeS s p w, atBirth, frame.held,
    write_peer v permitT, write_peer w permitS, ?_, ?_, afterWrite, held.held, actual, actualS, related, keeps⟩
  · simp [written, pool, overwrite]
  · simp [written, pool, overwrite]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
