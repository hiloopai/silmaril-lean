module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped

open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Separate)
open OpenCall (Program ScalarRel callExpr seq)
open Callee.Read (BodyUsing PendingUsing CallCertificateUsing ChildCertificate)

/-- The installed f bodies at the actual caller arguments each open one
scope, then pass related scalars to h. -/
abbrev EntryBodies (programT programS : Program) (argsT argsS : Source.Result) (rel : ScalarRel) :=
  ∃ fnT fnS v w,
    programT "f" = some fnT ∧ programS "f" = some fnS ∧
    fnT.apply argsT = Callee.Read.Scoped.entry (.val [v]) ∧
    fnS.apply argsS = Callee.Read.Scoped.entry (.val [w]) ∧ rel v w

/-- A flat certified g or the exact pair of empty-result g bodies. -/
abbrev GCertificateAt (programT programS : Program) (argT argS : Source.Result)
    (reads writes : Sparse.Place → Prop) (rel : ScalarRel) (depth : Bool) :=
  Callee.Read.CallCertificateAt programT programS "g" reads writes rel depth ∨
    ∃ fnT fnS, programT "g" = some fnT ∧ programS "g" = some fnS ∧
      fnT.apply argT = .val [] ∧ fnS.apply argS = .val []

abbrev GCertificate (programT programS : Program) (argT argS : Source.Result)
    (reads writes : Sparse.Place → Prop) (rel : ScalarRel) :=
  GCertificateAt programT programS argT argS reads writes rel false

structure Programs (m : Model) (placesF placesG : Sparse.Place → Prop) : Prop where
  f : EntryBodies m.targetProgram m.sourceProgram m.argFT m.argFS m.scalarRel
  child : ChildCertificate m.targetProgram m.sourceProgram placesF m.allowed m.scalarRel
  g : GCertificate m.targetProgram m.sourceProgram m.argGT m.argGS placesG m.allowed m.scalarRel
  storeSite : ∀ p, m.allowed p → Separate m p
  zero : m.scalarRel (.integer 0) (.integer 0)

abbrev Reserved (m : Model) := ReservedReadersUsing m

inductive AtGAt (m : Model) (reads : Sparse.Place → Prop) (depth : Bool) : Source.Expr → Source.Expr → Prop where
  | certified {t s} : Callee.Read.CallCertificateAt m.targetProgram m.sourceProgram "g" reads m.allowed m.scalarRel depth →
      Callee.Read.PendingAt reads m.allowed m.scalarRel depth "g" m.argGT m.argGS t s → AtGAt m reads depth t s
  | emptyCall {fnT fnS : OpenCall.Function} : m.targetProgram "g" = some fnT → m.sourceProgram "g" = some fnS →
      fnT.apply m.argGT = .val [] → fnS.apply m.argGS = .val [] →
      AtGAt m reads depth (callExpr "g" m.argGT) (callExpr "g" m.argGS)
  | emptyResult : AtGAt m reads depth (.val []) (.val [])

abbrev AtG (m : Model) (reads : Sparse.Place → Prop) := AtGAt m reads false

abbrev TailAt (m : Model) (placesF placesG : Sparse.Place → Prop) (depth : Bool) :=
  PhaseUsing m (fun _ _ => False) (AtGAt m placesG depth) placesF placesG

abbrev Tail (m : Model) (placesF placesG : Sparse.Place → Prop) := TailAt m placesF placesG false

/-- Pair the physical open world with the parent frame at its exact
projection under empty child closure. This frame retains the new call counter. -/
structure OpenFrame (m : Model) (placesF placesG : Sparse.Place → Prop)
    (child : CallId) (t s : Sparse.State) : Prop where
  world : Callee.Read.Scoped.OpenWorld m.allowed m.scalarRel m.view m.owners m.call child m.tag
    m.cell.location m.loc (.reserved false) t s
  reads : ReadSites placesF m.view (Entry.ownCall m.owners child []) m.loc t s
  parent : Reserved m placesF placesG (Callee.Read.Scoped.closed t child) (Callee.Read.Scoped.closed s child)

open Callee.Read.Scoped (opening inside)

/-- The open child can be binding its ID, dispatching h, running its flat
certificate, or closing with the scalar already substituted. -/
inductive InChild (m : Model) (reads : Sparse.Place → Prop) (child : CallId) :
    Source.Expr → Source.Expr → Prop where
  | bindId {v w : Sparse.Scalar} : m.scalarRel v w →
      InChild m reads child (opening (.val [.callId child]) (.val [v]))
        (opening (.val [.callId child]) (.val [w]))
  | dispatch {v w : Sparse.Scalar} : m.scalarRel v w →
      InChild m reads child (inside child (callExpr "h" (.val [v]))) (inside child (callExpr "h" (.val [w])))
  | running {eT eS : Source.Expr} : BodyUsing reads m.allowed m.scalarRel eT eS →
      InChild m reads child (inside child eT) (inside child eS)
  | exit {v w : Sparse.Scalar} : m.scalarRel v w →
      InChild m reads child (Callee.Read.Scoped.exit child v) (Callee.Read.Scoped.exit child w)

inductive Local (m : Model) (placesF placesG : Sparse.Place → Prop) : Slot → Slot → Prop where
  | dispatch {t s} : Reserved m placesF placesG t s → Local m placesF placesG
      (PhaseScheduler.entryT m t) (PhaseScheduler.entryS m s)
  | opening {t s} {v w : Sparse.Scalar} : m.scalarRel v w → Reserved m placesF placesG t s →
      Local m placesF placesG (.inl (seq (Callee.Read.Scoped.entry (.val [v])) m.restFT), t)
        (.inl (seq (Callee.Read.Scoped.entry (.val [w])) m.restFS), s)
  | child {child t s eT eS} : InChild m placesF child eT eS → OpenFrame m placesF placesG child t s →
      Local m placesF placesG (.inl (seq eT m.restFT), t) (.inl (seq eS m.restFS), s)
  | resume {t s} {v w : Sparse.Scalar} : m.scalarRel v w → Reserved m placesF placesG t s →
      Local m placesF placesG (.inl (seq (seq (.val [.poison]) (.val [v])) m.restFT), t)
        (.inl (seq (seq (.val [.poison]) (.val [w])) m.restFS), s)
  | result {t s} {v w : Sparse.Scalar} : m.scalarRel v w → Reserved m placesF placesG t s →
      Local m placesF placesG (.inl (seq (.val [v]) m.restFT), t) (.inl (seq (.val [w]) m.restFS), s)

abbrev Phase (m : Model) (placesF placesG : Sparse.Place → Prop) (t s : Slot) :=
  Local m placesF placesG t s ∨ Tail m placesF placesG t s

abbrev Related (m : Model) (placesF placesG : Sparse.Place → Prop) (spin : Sparse.Place)
    (v w : Sparse.Scalar) :=
  RelatedUsing m (Peers m.scalarRel spin v w) (Phase m placesF placesG) (fun _ => True)

/-- Scoped call microsteps match one for one. The ready endpoints and
target inversion refer to physical transitions at the selected caller. -/
abbrev Advance (m : Model) (placesF placesG : Sparse.Place → Prop)
    (t s : Sparse.State) (eT eS : Source.Expr) :=
  ∃ nextT nextS t' s',
    Scheduled.Step m.targetProgram t eT nextT t' ∧
    (∀ {next after}, Scheduled.Step m.targetProgram t eT next after → next = nextT ∧ after = t') ∧
    Scheduled.Step m.sourceProgram s eS nextS s' ∧
    Phase m placesF placesG (nextT, t') (nextS, s') ∧
    ∀ p, PhaseScheduler.Peer.Policy m p → PhaseScheduler.Peer.Keeps p t t' ∧ PhaseScheduler.Peer.Keeps p s s'

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped
