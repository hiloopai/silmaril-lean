module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested

open PhaseScheduler (Model)
open Callee.Read.Scoped (closed)
open Entry (initCall retagRoot)
open PhaseScheduler.Peer (Separate)

/-- The byte, tags and call of an acquired singleton reborrow. -/
structure Scope where
  location : Location
  old : Sparse.NumericTag
  via : Sparse.NumericTag
  call : CallId
  root : Sparse.Item

abbrev Scope.Live (scope : Scope) (m : Model) :=
  Protected.Live m scope.location scope.old scope.via scope.call scope.root

/-- Opening another scope uses the actual outer owner entry. -/
@[expose] def Scope.model (scope : Scope) (m : Model) : Model :=
  { m with owners := ChildOwners m scope.location scope.old scope.via scope.call }

/-- The inner call and reborrow use the counters at the actual opening. -/
@[expose] def freshScope (s : Sparse.State) (loc : Location) (old : Sparse.NumericTag) (root : Sparse.Item) : Scope :=
  ⟨loc, old, s.nextTag, s.nextCall, root⟩

/-- The inner frame holds in the current physical pair. The outer frame
holds at the exact result of the inner close, whose implicit read leaves
the borrow trees unchanged. -/
structure Live (m : Model) (outer inner : Scope) (t s : Sparse.State) : Prop where
  innerLive : inner.Live (outer.model m) t s
  outerAfter : outer.Live m (closed t inner.call) (closed s inner.call)
  disjoint : inner.location.1 ≠ outer.location.1

abbrev Opens (m : Model) (t s : Sparse.State) (framesT framesS : List Source.Frame) :=
  let v := Sparse.Scalar.callId s.nextCall
  Entry.Scheduled.Step m.targetProgram t (Source.fill framesT .initCall) (asThread (Source.fill framesT (.val [v]))) (initCall t) ∧
  (∀ {next after}, Entry.Scheduled.Step m.targetProgram t (Source.fill framesT .initCall) next after →
    next = asThread (Source.fill framesT (.val [v])) ∧ after = initCall t) ∧
  Entry.Scheduled.Step m.sourceProgram s (Source.fill framesS .initCall) (asThread (Source.fill framesS (.val [v]))) (initCall s)

abbrev AcquiresInner (m : Model) (outer : Scope) (loc : Location) (old : Sparse.NumericTag) (root : Sparse.Item)
    (t s : Sparse.State) (openT openS tagT tagS : List Source.Frame) :=
  let inner := freshScope s loc old root
  Opens m t s openT openS ∧
    Acquires (outer.model m) loc old inner.call root (initCall t) (initCall s) tagT tagS ∧
    Live m outer inner (retagRoot (initCall t) loc old inner.call root) (retagRoot (initCall s) loc old inner.call root)

/-- Physical state after opening and acquiring a fresh scope at this site. -/
@[expose] def acquiredState (scope : Scope) (s : Sparse.State) : Sparse.State :=
  retagRoot (initCall s) scope.location scope.old scope.call scope.root

/-- The two physical opens and retags in order. The second scope's IDs
are obtained from the first retag's actual successor. -/
abbrev AcquiresBoth (m : Model) (outerLoc innerLoc : Location) (outerOld innerOld : Sparse.NumericTag)
    (outerRoot innerRoot : Sparse.Item) (t s : Sparse.State)
    (outerOpenT outerOpenS outerTagT outerTagS innerOpenT innerOpenS innerTagT innerTagS : List Source.Frame) :=
  let outer := freshScope s outerLoc outerOld outerRoot
  Opens m t s outerOpenT outerOpenS ∧
  Acquires m outerLoc outerOld outer.call outerRoot (initCall t) (initCall s) outerTagT outerTagS ∧
  AcquiresInner m outer innerLoc innerOld innerRoot (acquiredState outer t) (acquiredState outer s)
    innerOpenT innerOpenS innerTagT innerTagS

/-- Actual closes in LIFO order, with both exact owner maps and the inner
read permission carried through the outer close. -/
abbrev Closes (m : Model) (outer inner : Scope) (t s : Sparse.State)
    (innerT innerS outerT outerS : List Source.Frame) :=
  let t' := closed t inner.call
  let s' := closed s inner.call
  let finalT := closed t' outer.call
  let finalS := closed s' outer.call
  Protected.Closes (outer.model m) inner.location inner.old inner.via inner.call t s innerT innerS ∧
  Protected.Closes m outer.location outer.old outer.via outer.call t' s' outerT outerS ∧
  Released inner.call finalT finalS ∧
  ((((inner.model (outer.model m)).owners.erase inner.call).erase outer.call) = m.owners) ∧
  (∀ tag, tag = inner.old ∨ tag = inner.via → ByteRead m inner.location tag finalT finalS) ∧
  (∀ tag, tag = outer.old ∨ tag = outer.via → ByteRead m outer.location tag finalT finalS)

structure PeerSite (m : Model) (outer inner : Scope) (p : Sparse.Place) : Prop where
  caller : Separate m p
  outerBlock : p.location.1 ≠ outer.location.1
  innerBlock : p.location.1 ≠ inner.location.1

/-- A two-slot schedule starts with a real write while both scopes are live.
The caller closes inner then outer and copies a byte through a retained tag. -/
abbrev PeerThenClosesAndCopies (m : Model) (outer inner : Scope) (t s : Sparse.State)
    (p : Sparse.Place) (v w : Sparse.Scalar) (peerRest : Source.Expr) (tag : Sparse.NumericTag) :=
  let caller := OpenCall.seq (.endCall (.val [.callId inner.call])) (closeThenCopy outer.call inner.location tag)
  let peerT := OpenCall.seq (Callee.store p v) peerRest
  let peerS := OpenCall.seq (Callee.store p w) peerRest
  let writtenT := OpenCall.overwrite t p.location v
  let writtenS := OpenCall.overwrite s p.location w
  let finalT := closed (closed writtenT inner.call) outer.call
  let finalS := closed (closed writtenS inner.call) outer.call
  let peerNext : Thread := .inl (OpenCall.seq (.val [.poison]) peerRest)
  let schedule := [1, 0, 0, 0, 0, 0]
  ∃ a b, m.scalarRel a b ∧
    Concurrent.PoolSteps (Entry.Scheduled.Step m.targetProgram)
      (Entry.Interleaved.FinitePools.pool (.inl caller, t) [.inl peerT]) schedule
      (Entry.Interleaved.FinitePools.pool (.inr (.val [a]), finalT) [peerNext]) ∧
    Concurrent.PoolSteps (Entry.Scheduled.Step m.sourceProgram)
      (Entry.Interleaved.FinitePools.pool (.inl caller, s) [.inl peerS]) schedule
      (Entry.Interleaved.FinitePools.pool (.inr (.val [b]), finalS) [peerNext]) ∧
    Parent m finalT finalS ∧ Released inner.call finalT finalS ∧ Released outer.call finalT finalS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Nested
