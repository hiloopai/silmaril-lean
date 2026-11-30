module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed

open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Separate Keeps)
open OpenCall (Program seq callExpr)
open Callee.Read.Scoped.Protected (redex bytePlace closeThenCopy ByteRead Released)

inductive Path where
  | root
  | child

@[expose] def Path.tag (path : Path) (borrow : Reborrow) (via : Sparse.NumericTag) : Sparse.NumericTag :=
  match path with
  | .root => borrow.old
  | .child => via

@[expose] def copy (borrow : Reborrow) (tag : Sparse.NumericTag) : Source.Expr :=
  .copy (.place (bytePlace borrow.location tag))

/-- Resolve the resumed place before closing. The copy runs after EndCall
and the discard of its result. -/
@[expose] def withPlace (id place : Source.Expr) : Source.Expr :=
  seq (.endCall id) (.copy place)

@[expose] def withPointer (id ptr : Source.Expr) : Source.Expr :=
  .letE (some "resumedPlace") (.deref ptr 1) (withPlace id (.var "resumedPlace"))

@[expose] def Path.operand (path : Path) (borrow : Reborrow) : Source.Expr :=
  match path with
  | .root => .val [.pointer borrow.location borrow.old]
  | .child => .var "resumedPointer"

@[expose] def callAndRead (path : Path) (borrow : Reborrow) (id : Source.Expr) (body : Source.Expr) : Source.Expr :=
  .letE (some "resumedPointer") body (withPointer id (path.operand borrow))

@[expose] def beforeChild (path : Path) (borrow : Reborrow) : Source.Expr :=
  let id : Source.Expr := .var "childCall"
  callAndRead path borrow id (.call (.val [.function "h"]) id)

@[expose] def entry (path : Path) (borrow : Reborrow) : Source.Expr :=
  .letE (some "childCall") .initCall (beforeChild path borrow)

abbrev EntryBodies (programT programS : Program) (argsT argsS : Source.Result) (path : Path) (borrow : Reborrow) :=
  ∃ fnT fnS, programT "f" = some fnT ∧ programS "f" = some fnS ∧
    fnT.apply argsT = entry path borrow ∧ fnS.apply argsS = entry path borrow

abbrev ChildBodies (programT programS : Program) (borrow : Reborrow) :=
  ∃ fnT fnS, programT "h" = some fnT ∧ programS "h" = some fnS ∧
    ∀ child, fnT.apply (.val [.callId child]) = redex borrow.location borrow.old child ∧
      fnS.apply (.val [.callId child]) = redex borrow.location borrow.old child

structure Programs (m : Model) (path : Path) (borrow : Reborrow) (reads : Sparse.Place → Prop) : Prop where
  f : EntryBodies m.targetProgram m.sourceProgram m.argFT m.argFS path borrow
  h : ChildBodies m.targetProgram m.sourceProgram borrow
  g : GCertificate m.targetProgram m.sourceProgram m.argGT m.argGS reads m.allowed m.scalarRel
  readSite : ∀ p, reads p → p.location.1 ≠ borrow.location.1
  storeSite : ∀ p, m.allowed p → Separate m p
  zero : m.scalarRel (.integer 0) (.integer 0)

inductive BeforeRetag (path : Path) (borrow : Reborrow) (child : CallId) : Source.Expr → Prop where
  | bindId :
      BeforeRetag path borrow child
        (.letE (some "childCall") (.val [.callId child])
          (beforeChild path borrow))
  | dispatch :
      BeforeRetag path borrow child
        (callAndRead path borrow (.val [.callId child]) (callExpr "h" (.val [.callId child])))
  | retag :
      BeforeRetag path borrow child
        (callAndRead path borrow (.val [.callId child]) (redex borrow.location borrow.old child))

inductive BeforeClose (path : Path) (borrow : Reborrow) (child : CallId) (via : Sparse.NumericTag) : Source.Expr → Prop where
  | bindPtr :
      BeforeClose path borrow child via
        (callAndRead path borrow (.val [.callId child]) (.val [.pointer borrow.location via]))
  | deref :
      BeforeClose path borrow child via
        (withPointer (.val [.callId child]) (.val [.pointer borrow.location (path.tag borrow via)]))
  | bindPlace :
      BeforeClose path borrow child via
        (.letE (some "resumedPlace") (.place (bytePlace borrow.location (path.tag borrow via)))
          (withPlace (.val [.callId child]) (.var "resumedPlace")))
  | close :
      BeforeClose path borrow child via (closeThenCopy child borrow.location (path.tag borrow via))

inductive AfterClose (borrow : Reborrow) (tag : Sparse.NumericTag) : Source.Expr → Prop where
  | discard : AfterClose borrow tag (seq (.val [.poison]) (copy borrow tag))
  | copy : AfterClose borrow tag (Resumed.copy borrow tag)

structure ReadFrame (m : Model) (path : Path) (borrow : Reborrow) (reads : Sparse.Place → Prop)
    (child : CallId) (via : Sparse.NumericTag) (t s : Sparse.State) : Prop where
  parent : Ready m reads t s
  byte : ByteRead m borrow.location (path.tag borrow via) t s
  released : Released child t s

inductive Local (m : Model) (path : Path) (borrow : Reborrow) (reads : Sparse.Place → Prop) : Slot → Slot → Prop where
  | dispatch {t s} : Before m borrow reads t s → Local m path borrow reads (PhaseScheduler.entryT m t) (PhaseScheduler.entryS m s)
  | opening {t s} : Before m borrow reads t s →
      Local m path borrow reads (.inl (seq (entry path borrow) m.restFT), t) (.inl (seq (entry path borrow) m.restFS), s)
  | empty {child e t s} : BeforeRetag path borrow child e → EmptyFrame m borrow reads child t s →
      Local m path borrow reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | live {child via e t s} : BeforeClose path borrow child via e → LiveFrame m borrow reads child via t s →
      Local m path borrow reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | resumed {child via e t s} : AfterClose borrow (path.tag borrow via) e →
      ReadFrame m path borrow reads child via t s →
      Local m path borrow reads (.inl (seq e m.restFT), t) (.inl (seq e m.restFS), s)
  | result {v w t s} : m.scalarRel v w → Ready m reads t s →
      Local m path borrow reads (.inl (seq (.val [v]) m.restFT), t) (.inl (seq (.val [w]) m.restFS), s)

abbrev Phase (m : Model) (path : Path) (borrow : Reborrow) (reads : Sparse.Place → Prop) (t s : Slot) :=
  Local m path borrow reads t s ∨ Tail m reads reads t s

abbrev Related (m : Model) (path : Path) (borrow : Reborrow) (reads : Sparse.Place → Prop) (spin : Sparse.Place)
    (v w : Sparse.Scalar) :=
  RelatedUsing m (Peers m.scalarRel spin v w) (Phase m path borrow reads) (fun _ => True)

abbrev Advance (m : Model) (path : Path) (borrow : Reborrow) (reads : Sparse.Place → Prop)
    (t s : Sparse.State) (eT eS : Source.Expr) :=
  ∃ nextT nextS t' s',
    Scheduled.Step m.targetProgram t eT nextT t' ∧
    (∀ {next after}, Scheduled.Step m.targetProgram t eT next after → next = nextT ∧ after = t') ∧
    Scheduled.Step m.sourceProgram s eS nextS s' ∧
    Phase m path borrow reads (nextT, t') (nextS, s') ∧
    ∀ p, p.location.1 ≠ borrow.location.1 → Keeps p t t' ∧ Keeps p s s'

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed
