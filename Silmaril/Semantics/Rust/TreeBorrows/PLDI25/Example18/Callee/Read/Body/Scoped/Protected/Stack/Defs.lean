module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack

open PhaseScheduler (Model)
open PhaseScheduler.Peer (Separate)
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected.Nested (Scope Opens freshScope acquiredState)
open Entry (OwnersBelow initCall ownCall)
open OpenCall (seq)

/-- The innermost scope is at the head. Owners are installed from the
outermost scope to the innermost scope. -/
@[expose] def owners (base : CallMap) : List Scope → CallMap
  | [] => base
  | top :: outer => ownCall (owners base outer) top.call [([top.old, top.via], top.location)]

@[expose] def model (base : Model) (scopes : List Scope) : Model :=
  { base with owners := owners base.owners scopes }

abbrev Away (block : Block) (scopes : List Scope) : Prop :=
  ∀ scope ∈ scopes, block ≠ scope.location.1

/-- Each outer frame holds at the exact result of popping the inner
frames. The implicit close reads for these scopes leave the trees intact. -/
inductive Held (base : Model) : List Scope → Sparse.State → Sparse.State → Prop where
  | nil {t s} : Parent base t s → Source.StateWF t → OwnersBelow base.owners s.nextTag → Held base [] t s
  | cons {top outer t s} :
      top.Live (model base outer) t s → Away top.location.1 outer →
      Held base outer (closed t top.call) (closed s top.call) → Held base (top :: outer) t s

abbrev Pushes (base : Model) (scopes : List Scope) (loc : Location) (old : Sparse.NumericTag) (root : Sparse.Item)
    (t s : Sparse.State) (openT openS retagT retagS : List Source.Frame) :=
  let top := freshScope s loc old root
  Opens (model base scopes) t s openT openS ∧
    Acquires (model base scopes) loc old top.call root (initCall t) (initCall s) retagT retagS ∧
    Held base (top :: scopes) (acquiredState top t) (acquiredState top s)

abbrev Pops (base : Model) (top : Scope) (outer : List Scope) (t s : Sparse.State)
    (framesT framesS : List Source.Frame) :=
  Closes (model base outer) top.location top.old top.via top.call t s framesT framesS ∧
    Held base outer (closed t top.call) (closed s top.call)

/-- The exact runtime state after the top-to-bottom sequence of closes. -/
@[expose] def unwindState (state : Sparse.State) : List Scope → Sparse.State
  | [] => state
  | top :: outer => unwindState (closed state top.call) outer

@[expose] def unwindOwners (owners : CallMap) : List Scope → CallMap
  | [] => owners
  | top :: outer => unwindOwners (owners.erase top.call) outer

@[expose] def unwindExpr (rest : Source.Expr) : List Scope → Source.Expr
  | [] => rest
  | top :: outer => seq (.endCall (.val [.callId top.call])) (unwindExpr rest outer)

abbrev Unwinds (base : Model) (scopes : List Scope) (t s : Sparse.State) (restT restS : Source.Expr) :=
  let finalT := unwindState t scopes
  let finalS := unwindState s scopes
  Concurrent.LocalSteps (Entry.Scheduled.Step base.targetProgram) (scopes.length * 2)
    (asThread (unwindExpr restT scopes)) t (asThread restT) finalT ∧
  Concurrent.LocalSteps (Entry.Scheduled.Step base.sourceProgram) (scopes.length * 2)
    (asThread (unwindExpr restS scopes)) s (asThread restS) finalS ∧
  Parent base finalT finalS ∧ Source.StateWF finalT ∧
  unwindOwners (model base scopes).owners scopes = base.owners ∧
  ∀ scope ∈ scopes, Released scope.call finalT finalS

structure PeerSite (base : Model) (scopes : List Scope) (p : Sparse.Place) : Prop where
  caller : Separate base p
  away : Away p.location.1 scopes

/-- The input to a retag, before allocating its fresh call ID and tag. -/
structure Reborrow where
  location : Location
  old : Sparse.NumericTag
  root : Sparse.Item

abbrev Reborrow.Admitted (site : Reborrow) (m : Model) :=
  Site m site.location site.old site.root

@[expose] def Reborrow.fresh (site : Reborrow) (s : Sparse.State) : Scope :=
  freshScope s site.location site.old site.root

/-- The pending scope starts at a real InitCall successor. The outer
stack and the next retag site are carried at the state before the open. -/
inductive Pending (m : Model) (scopes : List Scope) (site : Reborrow) :
    CallId → Sparse.State → Sparse.State → Prop where
  | opened {t s} : Held m scopes t s → site.Admitted m t s → Away site.location.1 scopes →
      Pending m scopes site s.nextCall (initCall t) (initCall s)

abbrev OpensPending (m : Model) (scopes : List Scope) (site : Reborrow)
    (t s : Sparse.State) (framesT framesS : List Source.Frame) :=
  Opens (model m scopes) t s framesT framesS ∧ Pending m scopes site s.nextCall (initCall t) (initCall s)

abbrev RetagsPending (m : Model) (scopes : List Scope) (site : Reborrow)
    (call : CallId) (t s : Sparse.State) (framesT framesS : List Source.Frame) :=
  let top : Scope := ⟨site.location, site.old, s.nextTag, call, site.root⟩
  Acquires (model m scopes) site.location site.old call site.root t s framesT framesS ∧
    Held m (top :: scopes) (Entry.retagRoot t site.location site.old call site.root)
      (Entry.retagRoot s site.location site.old call site.root)

/-- A closed script for a push site at the actual fresh ID. The script
discards the open result and the pointer returned by retag. -/
@[expose] def pushExpr (scope : Scope) (rest : Source.Expr) : Source.Expr :=
  seq .initCall (seq (redex scope.location scope.old scope.call) rest)

abbrev ThreeScopes (m : Model) (t s : Sparse.State) (first second third : Reborrow)
    (p : Sparse.Place) (v w : Sparse.Scalar) :=
  let a := first.fresh s
  let b := second.fresh (acquiredState a s)
  let c := third.fresh (acquiredState b (acquiredState a s))
  let scopes := [c, b, a]
  let currentT := acquiredState c (acquiredState b (acquiredState a t))
  let currentS := acquiredState c (acquiredState b (acquiredState a s))
  let writtenT := OpenCall.overwrite currentT p.location v
  let writtenS := OpenCall.overwrite currentS p.location w
  let finalT := unwindState writtenT scopes
  let finalS := unwindState writtenS scopes
  let rest : Source.Expr := .val []
  let caller := pushExpr a (pushExpr b (pushExpr c (unwindExpr rest scopes)))
  let peerT := seq (Callee.store p v) rest
  let peerS := seq (Callee.store p w) rest
  let next : Thread := .inl (seq (.val [.poison]) rest)
  let schedule := List.replicate 12 0 ++ [1] ++ List.replicate 6 0
  let pool := Entry.Interleaved.FinitePools.pool
  Concurrent.PoolSteps (Entry.Scheduled.Step m.targetProgram) (pool (.inl caller, t) [.inl peerT]) schedule
      (pool (.inr (.val []), finalT) [next]) ∧
  Concurrent.PoolSteps (Entry.Scheduled.Step m.sourceProgram) (pool (.inl caller, s) [.inl peerS]) schedule
      (pool (.inr (.val []), finalS) [next]) ∧
  Held m scopes currentT currentS ∧ Held m scopes writtenT writtenS ∧
  Parent m finalT finalS ∧ unwindOwners (model m scopes).owners scopes = m.owners ∧
  (∀ scope ∈ scopes, Released scope.call finalT finalS) ∧
  finalT.heap p.location = some v ∧ finalS.heap p.location = some w

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack
