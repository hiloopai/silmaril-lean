module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS

open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Keeps Separate)
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected (redex)
open Callee.Read.Scoped.Protected.Nested (Scope)
open Callee.Read.Scoped.Protected.Stack (Held unwindState)
open OpenCall (Program seq callExpr)

/-- One invocation of a certified mutable reborrow helper. -/
structure ScopeSite where
  helper : String
  site : Callee.Read.Scoped.Protected.Stack.Reborrow

abbrev ScopeSite.block (node : ScopeSite) := node.site.location.1

@[expose] def ScopeSite.borrow (node : ScopeSite) : Reborrow :=
  ⟨node.site.location, node.site.old, node.site.root⟩

@[expose] def closeWith (id : Source.Expr) : Source.Expr := seq (.endCall id) (.val [.poison])

@[expose] def continuation (id : Source.Expr) (inside : Source.Expr) : Source.Expr :=
  seq inside (closeWith id)

@[expose] def withId (node : ScopeSite) (inside id : Source.Expr) : Source.Expr :=
  seq (.call (.val [.function node.helper]) id) (continuation id inside)

/-- One named open per plan node. The binder in each interior scope
shadows the outer name, while the outer close keeps its own binding. -/
@[expose] def body : List ScopeSite → Source.Expr
  | [] => .val [.poison]
  | node :: rest => .letE (some "scopeId") .initCall (withId node (body rest) (.var "scopeId"))

abbrev Away (plan : List ScopeSite) (p : Sparse.Place) :=
  ∀ node ∈ plan, p.location.1 ≠ node.block

abbrev PeerSites (plan : List ScopeSite) (footprints : List Footprint) :=
  ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, footprints[j]? = some fp → p ∈ fp → Away plan p

abbrev EntryBodies (target source : Program) (argT argS : Source.Result) (plan : List ScopeSite) :=
  ∃ fT fS, target "f" = some fT ∧ source "f" = some fS ∧
    fT.apply argT = body plan ∧ fS.apply argS = body plan

/-- The finite protected scopes in `f` are independent of the active callee grammar. -/
structure ScopePrograms (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) : Prop where
  f : EntryBodies m.targetProgram m.sourceProgram m.argFT m.argFS plan
  helpers : ∀ node ∈ plan, Nested.HelperBodies m.targetProgram m.sourceProgram node.helper node.borrow
  readSite : ∀ p, reads p → Away plan p

structure ProgramsAt (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) (depth : Bool) : Prop where
  f : EntryBodies m.targetProgram m.sourceProgram m.argFT m.argFS plan
  helpers : ∀ node ∈ plan, Nested.HelperBodies m.targetProgram m.sourceProgram node.helper node.borrow
  g : GCertificateAt m.targetProgram m.sourceProgram m.argGT m.argGS reads m.allowed m.scalarRel depth
  childG : depth = true → Callee.Read.ChildCertificate m.targetProgram m.sourceProgram reads m.allowed m.scalarRel
  readSite : ∀ p, reads p → Away plan p
  storeSite : ∀ p, m.allowed p → Separate m p
  zero : m.scalarRel (.integer 0) (.integer 0)

abbrev ProgramsAt.scopes {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {depth : Bool}
    (p : ProgramsAt m plan reads depth) : ScopePrograms m plan reads :=
  ⟨p.f, p.helpers, p.readSite⟩

abbrev Programs (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) :=
  ProgramsAt m plan reads false

/-- Every outstanding close corresponds to the actual ID in a live frame. -/
@[expose] def frames (scopes : List Scope) (rest : Source.Expr) : List Source.Frame :=
  scopes.map (fun scope => .letRhs none (closeWith (.val [.callId scope.call]))) ++ [.letRhs none rest]

structure Frame (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop)
    (scopes : List Scope) (todo : List ScopeSite) (t s : Sparse.State) : Prop where
  held : Held m scopes t s
  ready : Ready m reads (unwindState t scopes) (unwindState s scopes)
  sites : ∀ node ∈ todo, node.site.Admitted m t s
  distinct : todo.Pairwise (fun a b => b.block ≠ a.block)
  fresh : ∀ node ∈ todo, Callee.Read.Scoped.Protected.Stack.Away node.block scopes
  upcoming : ∀ node ∈ todo, node ∈ plan
  opened : ∀ scope ∈ scopes, ∃ node ∈ plan, scope.location.1 = node.block

inductive Pending (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop)
    (scopes : List Scope) (node : ScopeSite) (todo : List ScopeSite) : CallId → Sparse.State → Sparse.State → Prop where
  | opened {t s} : Frame m plan reads scopes (node :: todo) t s →
      Pending m plan reads scopes node todo s.nextCall (Entry.initCall t) (Entry.initCall s)

inductive Waiting (node : ScopeSite) (todo : List ScopeSite) (call : CallId) : Source.Expr → Prop where
  | bind : Waiting node todo call
      (.letE (some "scopeId") (.val [.callId call]) (withId node (body todo) (.var "scopeId")))
  | dispatch : Waiting node todo call (withId node (body todo) (.val [.callId call]))
  | retag : Waiting node todo call
      (seq (redex node.site.location node.site.old call) (continuation (.val [.callId call]) (body todo)))

inductive Local (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) : Slot → Slot → Prop where
  | dispatch {t s} : Frame m plan reads [] plan t s →
      Local m plan reads (PhaseScheduler.entryT m t) (PhaseScheduler.entryS m s)
  | body {scopes todo t s} : Frame m plan reads scopes todo t s →
      Local m plan reads
        (.inl (Source.fill (frames scopes m.restFT) (CPS.body todo)), t)
        (.inl (Source.fill (frames scopes m.restFS) (CPS.body todo)), s)
  | pending {scopes node todo call e t s} : Waiting node todo call e →
      Pending m plan reads scopes node todo call t s →
      Local m plan reads (.inl (Source.fill (frames scopes m.restFT) e), t)
        (.inl (Source.fill (frames scopes m.restFS) e), s)
  | tagged {top scopes todo t s} : Frame m plan reads (top :: scopes) todo t s →
      Local m plan reads
        (.inl (Source.fill (frames scopes m.restFT)
          (seq (.val [.pointer top.location top.via]) (continuation (.val [.callId top.call]) (CPS.body todo)))), t)
        (.inl (Source.fill (frames scopes m.restFS)
          (seq (.val [.pointer top.location top.via]) (continuation (.val [.callId top.call]) (CPS.body todo)))), s)
  | closing {top scopes t s} : Frame m plan reads (top :: scopes) [] t s →
      Local m plan reads
        (.inl (Source.fill (frames scopes m.restFT) (closeWith (.val [.callId top.call]))), t)
        (.inl (Source.fill (frames scopes m.restFS) (closeWith (.val [.callId top.call]))), s)
  | closed {scopes t s} : Frame m plan reads scopes [] t s →
      Local m plan reads
        (.inl (Source.fill (frames scopes m.restFT) (seq (.val [.poison]) (.val [.poison]))), t)
        (.inl (Source.fill (frames scopes m.restFS) (seq (.val [.poison]) (.val [.poison]))), s)

abbrev TailUsing (m : Model) (reads : Sparse.Place → Prop) (pending : Source.Expr → Source.Expr → Prop) :=
  Readers.PhaseUsing m (fun _ _ => False) pending reads reads

abbrev PhaseUsing (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop)
    (pending : Source.Expr → Source.Expr → Prop) (t s : Slot) :=
  Local m plan reads t s ∨ TailUsing m reads pending t s

abbrev PhaseAt (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) (depth : Bool) (t s : Slot) :=
  Local m plan reads t s ∨ TailAt m reads reads depth t s

abbrev Phase (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) := PhaseAt m plan reads false

abbrev Related (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) (spin : Sparse.Place)
    (v w : Sparse.Scalar) :=
  RelatedUsing m (Peers m.scalarRel spin v w) (Phase m plan reads) (fun _ => True)

abbrev AdvanceUsing (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop)
    (pending : Source.Expr → Source.Expr → Prop)
    (t s : Sparse.State) (eT eS : Source.Expr) :=
  ∃ nextT nextS t' s',
    Scheduled.Step m.targetProgram t eT nextT t' ∧
    (∀ {next after}, Scheduled.Step m.targetProgram t eT next after → next = nextT ∧ after = t') ∧
    Scheduled.Step m.sourceProgram s eS nextS s' ∧
    PhaseUsing m plan reads pending (nextT, t') (nextS, s') ∧
    ∀ p, Away plan p → Keeps p t t' ∧ Keeps p s s'

abbrev AdvanceAt (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) (depth : Bool) :=
  AdvanceUsing m plan reads (Scoped.AtGAt m reads depth)

abbrev Advance (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) := AdvanceAt m plan reads false

/-- The two-slot regression exposes its three live scopes, the actual peer
cycle, the physical unwind, and the source schedule supplied by the pool matcher. -/
abbrev ThreeScopeTrace (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop)
    (p : Sparse.Place) (v w : Sparse.Scalar) (target source : Pool) :=
  ∃ live t s matched reached,
    let caller := Sum.inl (Source.fill (frames live m.restFT) (body []))
    let before := pool (caller, t) [.inl call]
    let writtenT := OpenCall.overwrite t p.location v
    let writtenS := OpenCall.overwrite s p.location w
    let after := pool (caller, writtenT) [.inl call]
    let finalT := unwindState writtenT live
    let finalS := unwindState writtenS live
    let final := pool (asThread m.restFT, finalT) [.inl call]
    let schedule := List.replicate 28 0 ++ [1, 1, 1] ++ List.replicate 10 0
    live.length = 3 ∧ Held m live t s ∧ Held m live writtenT writtenS ∧
    Concurrent.PoolSteps (Scheduled.Step m.targetProgram) target (List.replicate 28 0) before ∧
    Concurrent.PoolSteps (Scheduled.Step m.targetProgram) before [1, 1, 1] after ∧
    Concurrent.PoolSteps (Scheduled.Step m.targetProgram) after (List.replicate 10 0) final ∧
    finalT.heap p.location = some v ∧ Ready m reads finalT finalS ∧
    Concurrent.PoolSteps (Scheduled.Step m.sourceProgram) source matched reached ∧
    PhaseScheduler.Peer.Adapter.MatchesSchedule schedule matched ∧
    Related m plan reads p v w [[p]] final reached

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
