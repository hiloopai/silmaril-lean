module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested

open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps Separate)
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected (Site ByteRead bytePlace closeThenCopy redex)
open Callee.Read.Scoped.Protected.Nested (Scope)
open OpenCall (Program seq callExpr)

/-- The inner ID is bound inside the outer scope. Both helpers return
their reborrow pointers, which this caller discards. -/
@[expose] def innerBody (inner : Reborrow) (outer id : Source.Expr) : Source.Expr :=
  seq (.call (.val [.function "hInner"]) id)
    (seq (.endCall id) (seq (.endCall outer) (.copy (.place (bytePlace inner.location inner.old)))))

@[expose] def innerEntry (inner : Reborrow) (outer : Source.Expr) : Source.Expr :=
  .letE (some "innerId") .initCall (innerBody inner outer (.var "innerId"))

@[expose] def outerBody (inner : Reborrow) (id : Source.Expr) : Source.Expr :=
  seq (.call (.val [.function "hOuter"]) id) (innerEntry inner id)

@[expose] def entry (inner : Reborrow) : Source.Expr :=
  .letE (some "outerId") .initCall (outerBody inner (.var "outerId"))

abbrev EntryBodies (programT programS : Program) (argsT argsS : Source.Result) (inner : Reborrow) :=
  ∃ fnT fnS, programT "f" = some fnT ∧ programS "f" = some fnS ∧
    fnT.apply argsT = entry inner ∧ fnS.apply argsS = entry inner

abbrev HelperBodies (programT programS : Program) (name : String) (site : Reborrow) :=
  ∃ fnT fnS, programT name = some fnT ∧ programS name = some fnS ∧
    ∀ call, fnT.apply (.val [.callId call]) = redex site.location site.old call ∧
      fnS.apply (.val [.callId call]) = redex site.location site.old call

abbrev Away (outer inner : Reborrow) (p : Sparse.Place) :=
  p.location.1 ≠ outer.location.1 ∧ p.location.1 ≠ inner.location.1

abbrev PeerSites (outer inner : Reborrow) (footprints : List Footprint) :=
  ∀ {j : Nat} {footprint : Footprint} {p : Sparse.Place},
    footprints[j]? = some footprint → p ∈ footprint → Away outer inner p

structure Programs (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop) : Prop where
  f : EntryBodies m.targetProgram m.sourceProgram m.argFT m.argFS inner
  outerHelper : HelperBodies m.targetProgram m.sourceProgram "hOuter" outer
  innerHelper : HelperBodies m.targetProgram m.sourceProgram "hInner" inner
  g : GCertificate m.targetProgram m.sourceProgram m.argGT m.argGS reads m.allowed m.scalarRel
  apart : inner.location.1 ≠ outer.location.1
  readSite : ∀ p, reads p → Away outer inner p
  storeSite : ∀ p, m.allowed p → Separate m p
  zero : m.scalarRel (.integer 0) (.integer 0)

abbrev reborrowSite (b : Reborrow) (m : Model) :=
  Site m b.location b.old b.root

@[expose] def reborrowScope (b : Reborrow) (call : CallId) (via : Sparse.NumericTag) : Scope :=
  ⟨b.location, b.old, via, call, b.root⟩

structure BeforeBoth (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop) (t s : Sparse.State) : Prop where
  outer : Before m outer reads t s
  inner : reborrowSite inner m t s

structure OpenOuter (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop)
    (call : CallId) (t s : Sparse.State) : Prop where
  outer : EmptyFrame m outer reads call t s
  inner : reborrowSite inner m t s

structure OuterOnly (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop)
    (call : CallId) (via : Sparse.NumericTag) (t s : Sparse.State) : Prop where
  outer : LiveFrame m outer reads call via t s
  inner : reborrowSite inner m t s
  bounds : Entry.OwnersBelow m.owners s.nextTag

/-- The empty inner scope is at the exact physical InitCall successor.
Keeping the pre-open state allows reuse of the checked nested retag. -/
inductive OpenInner (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop)
    (outerCall : CallId) (via : Sparse.NumericTag) : CallId → Sparse.State → Sparse.State → Prop where
  | opened {t s} : OuterOnly m outer inner reads outerCall via t s →
      OpenInner m outer inner reads outerCall via s.nextCall (Entry.initCall t) (Entry.initCall s)

structure BothLive (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop)
    (a b : CallId) (x y : Sparse.NumericTag) (t s : Sparse.State) : Prop where
  held : Callee.Read.Scoped.Protected.Stack.Held m [reborrowScope inner b y, reborrowScope outer a x] t s
  afterInner : LiveFrame m outer reads a x (closed t b) (closed s b)

structure ClosingOuter (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop)
    (call : CallId) (via : Sparse.NumericTag) (t s : Sparse.State) : Prop where
  outer : LiveFrame m outer reads call via t s
  resumed : ByteRead m inner.location inner.old (closed t call) (closed s call)

structure Resumed (m : Model) (inner : Reborrow) (reads : Sparse.Place → Prop) (t s : Sparse.State) : Prop where
  parent : Ready m reads t s
  byte : ByteRead m inner.location inner.old t s

@[expose] def copy (inner : Reborrow) : Source.Expr := .copy (.place (bytePlace inner.location inner.old))

@[expose] def closeOuter (inner : Reborrow) (a : CallId) : Source.Expr :=
  closeThenCopy a inner.location inner.old

@[expose] def closeInner (inner : Reborrow) (a b : CallId) : Source.Expr :=
  seq (.endCall (.val [.callId b])) (closeOuter inner a)

inductive Retag (site : Reborrow) (name : String) (call : CallId) (rest : Source.Expr) : Source.Expr → Prop where
  | dispatch : Retag site name call rest (seq (callExpr name (.val [.callId call])) rest)
  | redex : Retag site name call rest (seq (redex site.location site.old call) rest)

inductive BeforeInnerOpen (outer inner : Reborrow) (call : CallId) (via : Sparse.NumericTag) : Source.Expr → Prop where
  | discard : BeforeInnerOpen outer inner call via
      (seq (.val [.pointer outer.location via]) (innerEntry inner (.val [.callId call])))
  | opening : BeforeInnerOpen outer inner call via (innerEntry inner (.val [.callId call]))

inductive BeforeInnerClose (inner : Reborrow) (a b : CallId) (via : Sparse.NumericTag) : Source.Expr → Prop where
  | discard : BeforeInnerClose inner a b via (seq (.val [.pointer inner.location via]) (closeInner inner a b))
  | close : BeforeInnerClose inner a b via (closeInner inner a b)

inductive BeforeOuterClose (inner : Reborrow) (a : CallId) : Source.Expr → Prop where
  | discard : BeforeOuterClose inner a (seq (.val [.poison]) (closeOuter inner a))
  | close : BeforeOuterClose inner a (closeOuter inner a)

inductive BeforeCopy (inner : Reborrow) : Source.Expr → Prop where
  | discard : BeforeCopy inner (seq (.val [.poison]) (copy inner))
  | copy : BeforeCopy inner (copy inner)

inductive Local (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop) : Slot → Slot → Prop where
  | dispatch {t s} : BeforeBoth m outer inner reads t s →
      Local m outer inner reads (PhaseScheduler.entryT m t) (PhaseScheduler.entryS m s)
  | opening {t s} : BeforeBoth m outer inner reads t s →
      Local m outer inner reads (.inl (seq (entry inner) m.restFT), t) (.inl (seq (entry inner) m.restFS), s)
  | bindOuter {a t s} : OpenOuter m outer inner reads a t s →
      Local m outer inner reads
        (.inl (seq (.letE (some "outerId") (.val [.callId a]) (outerBody inner (.var "outerId"))) m.restFT), t)
        (.inl (seq (.letE (some "outerId") (.val [.callId a]) (outerBody inner (.var "outerId"))) m.restFS), s)
  | retagOuter {a e t s} : Retag outer "hOuter" a (innerEntry inner (.val [.callId a])) e →
      OpenOuter m outer inner reads a t s →
      Local m outer inner reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | outerOnly {a x e t s} : BeforeInnerOpen outer inner a x e → OuterOnly m outer inner reads a x t s →
      Local m outer inner reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | bindInner {a b x t s} : OpenInner m outer inner reads a x b t s →
      Local m outer inner reads
        (.inl (seq (.letE (some "innerId") (.val [.callId b]) (innerBody inner (.val [.callId a]) (.var "innerId"))) m.restFT), t)
        (.inl (seq (.letE (some "innerId") (.val [.callId b]) (innerBody inner (.val [.callId a]) (.var "innerId"))) m.restFS), s)
  | retagInner {a b x e t s} : Retag inner "hInner" b (closeInner inner a b) e →
      OpenInner m outer inner reads a x b t s →
      Local m outer inner reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | both {a b x y e t s} : BeforeInnerClose inner a b y e → BothLive m outer inner reads a b x y t s →
      Local m outer inner reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | closingOuter {a x e t s} : BeforeOuterClose inner a e → ClosingOuter m outer inner reads a x t s →
      Local m outer inner reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | resumed {e t s} : BeforeCopy inner e → Resumed m inner reads t s →
      Local m outer inner reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | result {v w t s} : m.scalarRel v w → Ready m reads t s →
      Local m outer inner reads (.inl (seq (.val [v]) m.restFT), t) (.inl (seq (.val [w]) m.restFS), s)

abbrev Phase (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop) (t s : Slot) :=
  Local m outer inner reads t s ∨ Tail m reads reads t s

abbrev Related (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop) (spin : Sparse.Place)
    (v w : Sparse.Scalar) :=
  RelatedUsing m (Peers m.scalarRel spin v w) (Phase m outer inner reads) (fun _ => True)

abbrev Advance (m : Model) (outer inner : Reborrow) (reads : Sparse.Place → Prop)
    (t s : Sparse.State) (eT eS : Source.Expr) :=
  ∃ nextT nextS t' s',
    Scheduled.Step m.targetProgram t eT nextT t' ∧
    (∀ {next after}, Scheduled.Step m.targetProgram t eT next after → next = nextT ∧ after = t') ∧
    Scheduled.Step m.sourceProgram s eS nextS s' ∧
    Phase m outer inner reads (nextT, t') (nextS, s') ∧
    ∀ p, Away outer inner p → Keeps p t t' ∧ Keeps p s s'

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
