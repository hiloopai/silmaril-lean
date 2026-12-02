module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers

open PhaseScheduler (Model Slot Active CleanupPhase)
open PhaseScheduler.Aliases (Reserved afterCopy atStore afterStore)
open Scheduled.Read (PublicRead ReaderTables FinitePoolCode)
open OpenCall (Program callExpr seq)

/-- The values already loaded at a named binding or return are part of the
expression pair. A peer overwrite can change the heap without changing them. -/
inductive ReaderAt (rel : OpenCall.ScalarRel) (name : String) (p : Sparse.Place)
    (argT argS : Source.Result) : Source.Expr → Source.Expr → Prop where
  | dispatch : ReaderAt rel name p argT argS (callExpr name argT) (callExpr name argS)
  | copy : ReaderAt rel name p argT argS (Callee.Read.body p) (Callee.Read.body p)
  | bind {v w : Sparse.Scalar} : rel v w →
      ReaderAt rel name p argT argS (Callee.Read.loaded v) (Callee.Read.loaded w)
  | discard {v w : Sparse.Scalar} : rel v w →
      ReaderAt rel name p argT argS (.val [v]) (.val [w])

structure Programs (m : Model) (pF pG : Sparse.Place) : Prop where
  target : ReaderTables m.targetProgram pF pG
  source : ReaderTables m.sourceProgram pF pG
  otherBlock : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1
  zero : m.scalarRel (.integer 0) (.integer 0)

/-- Read permissions for all sites of a certified body remain live between
its selected reductions. An earlier loaded value belongs to the syntax. -/
abbrev ReadSites (allowed : Sparse.Place → Prop) (view : HeapletView) (owners : CallMap)
    (loc : Location) (t s : Sparse.State) :=
  ∀ p, allowed p → PublicRead view owners loc t s p

structure ReservedReadersUsing (m : Model) (sitesF sitesG : Sparse.Place → Prop) (t s : Sparse.State) : Prop where
  held : Reserved m t s
  f : ReadSites sitesF m.view m.owners m.loc t s
  g : ReadSites sitesG m.view m.owners m.loc t s

structure ActiveReaderUsing (m : Model) (sitesG : Sparse.Place → Prop) (t s : Sparse.State) : Prop where
  held : Active m t s
  g : ReadSites sitesG m.activeView m.owners m.loc t s

inductive PhaseUsing (m : Model) (atF atG : Source.Expr → Source.Expr → Prop)
    (sitesF sitesG : Sparse.Place → Prop) : Slot → Slot → Prop where
  | f {eT eS : Source.Expr} {t s : Sparse.State} :
      atF eT eS → ReservedReadersUsing m sitesF sitesG t s →
      PhaseUsing m atF atG sitesF sitesG (.inl (seq eT m.restFT), t) (.inl (seq eS m.restFS), s)
  | copy {t s : Sparse.State} :
      ReservedReadersUsing m sitesF sitesG t s →
      PhaseUsing m atF atG sitesF sitesG (.inl m.restFT, t) (.inl m.restFS, s)
  | deref {t s : Sparse.State} :
      ReservedReadersUsing m sitesF sitesG t s →
      PhaseUsing m atF atG sitesF sitesG (.inl (afterCopy m true), t) (.inl (afterCopy m false), s)
  | write {t s : Sparse.State} :
      ReservedReadersUsing m sitesF sitesG t s →
      PhaseUsing m atF atG sitesF sitesG (.inl (atStore m true), t) (.inl (atStore m false), s)
  | discard {t s : Sparse.State} :
      ActiveReaderUsing m sitesG t s →
      PhaseUsing m atF atG sitesF sitesG (.inl (afterStore m true), t) (.inl (afterStore m false), s)
  | g {eT eS : Source.Expr} {t s : Sparse.State} :
      atG eT eS → ActiveReaderUsing m sitesG t s →
      PhaseUsing m atF atG sitesF sitesG (.inl (seq eT m.restGT), t) (.inl (seq eS m.restGS), s)
  | cleanup {t s : Slot} : CleanupPhase m t s → PhaseUsing m atF atG sitesF sitesG t s

abbrev Phase (m : Model) (pF pG : Sparse.Place) :=
  PhaseUsing m (ReaderAt m.scalarRel "f" pF m.argFT m.argFS) (ReaderAt m.scalarRel "g" pG m.argGT m.argGS)
    (· = pF) (· = pG)

inductive ReaderNext (pending : Source.Expr → Source.Expr → Prop)
    (restT restS : Source.Expr) : Thread → Thread → Prop where
  | same {et es} : pending et es →
      ReaderNext pending restT restS (.inl (seq et restT)) (.inl (seq es restS))
  | done : ReaderNext pending restT restS (.inl restT) (.inl restS)

abbrev ReaderAdvance (programT programS : Program) (pending : Source.Expr → Source.Expr → Prop)
    (restT restS eT eS : Source.Expr) (t s : Sparse.State) : Prop :=
  ∃ nextT nextS, Activation.Step programT t (seq eT restT) nextT t ∧
      (∀ {peer after}, Activation.Step programT t (seq eT restT) peer after → peer = nextT ∧ after = t) ∧
      Activation.Step programS s (seq eS restS) nextS s ∧
      ReaderNext pending restT restS nextT nextS

abbrev CallAdvanceUsing (m : Model) (pending : Source.Expr → Source.Expr → Prop)
    (frame : Sparse.State → Sparse.State → Prop)
    (effect : Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop)
    (restT restS eT eS : Source.Expr) (t s : Sparse.State) : Prop :=
  ∃ nextT nextS t' s', Activation.Step m.targetProgram t (seq eT restT) nextT t' ∧
      (∀ {peer after}, Activation.Step m.targetProgram t (seq eT restT) peer after → peer = nextT ∧ after = t') ∧
      Activation.Step m.sourceProgram s (seq eS restS) nextS s' ∧
      ReaderNext pending restT restS nextT nextS ∧ frame t' s' ∧
      effect t s t' s'

/-- A selected call reduction steps both sides, updates the phase's
world and keeps the concrete bytes and trees of all policy-approved peers. -/
abbrev CallAdvance (m : Model) (pending : Source.Expr → Source.Expr → Prop)
    (frame : Sparse.State → Sparse.State → Prop)
    (restT restS eT eS : Source.Expr) (t s : Sparse.State) : Prop :=
  CallAdvanceUsing m pending frame
    (fun t s t' s' => ∀ p, PhaseScheduler.Peer.Policy m p →
      PhaseScheduler.Peer.Keeps p t t' ∧ PhaseScheduler.Peer.Keeps p s s')
    restT restS eT eS t s

/-- The call-only interface of the shared reader caller proof. The
implementations provide the exact reductions under the caller's two lets. -/
structure CallSteps (m : Model) (f g : Source.Expr → Source.Expr → Prop)
    (sitesF sitesG : Sparse.Place → Prop) : Prop where
  otherBlock : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1
  zero : m.scalarRel (.integer 0) (.integer 0)
  dispatchG : g (OpenCall.callExpr "g" m.argGT) (OpenCall.callExpr "g" m.argGS)
  nextF : ∀ {eT eS : Source.Expr} {t s : Sparse.State},
    ReservedReadersUsing m sitesF sitesG t s → f eT eS →
    CallAdvance m f (ReservedReadersUsing m sitesF sitesG) m.restFT m.restFS eT eS t s
  nextG : ∀ {eT eS : Source.Expr} {t s : Sparse.State},
    ActiveReaderUsing m sitesG t s → g eT eS →
    Concurrent.Reducible (Scheduled.Step m.sourceProgram) s (seq eS m.restGS) →
    CallAdvance m g (ActiveReaderUsing m sitesG) m.restGT m.restGS eT eS t s

abbrev Related (m : Model) (pF pG : Sparse.Place) :=
  RelatedWith m (Phase m pF pG) FinitePoolCode

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers
