module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Trace.Defs

/-!
# Phase-indexed simulation of the selected Example 18 slot

The program starts at the Reserved call to `f` and runs without forks.
Its phase relation follows the admitted calls, the literal activation, the
local cleanup, the published call payload, and the empty result. In the
singleton scheduler presentation the slot carries its physical state.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

open OpenCall (Program ResultRel ScalarRel seq callExpr)

structure Model where
  targetProgram : Program
  sourceProgram : Program
  allowed : Sparse.Place → Prop
  scalarRel : ScalarRel
  resultRel : ResultRel
  view : HeapletView
  owners : CallMap
  call : CallId
  root : Sparse.NumericTag
  via : Sparse.NumericTag
  cell : Sparse.Place
  loc : Location
  argFT : Source.Result
  argFS : Source.Result
  argGT : Source.Result
  argGS : Source.Result

@[expose] def Model.tag (m : Model) : Tag := [m.root, m.via]

@[expose] def Model.activeView (m : Model) : HeapletView := Activation.activeView m.view m.tag m.loc

@[expose] def Model.publicView (m : Model) : HeapletView := (m.activeView.free m.cell.location).publish m.tag

@[expose] def Model.restFT (m : Model) : Source.Expr := OpenCall.afterF m.cell m.call m.argGT true
@[expose] def Model.restFS (m : Model) : Source.Expr := OpenCall.afterF m.cell m.call m.argGS false
@[expose] def Model.restGT (m : Model) : Source.Expr := OpenCall.afterG m.cell m.call true
@[expose] def Model.restGS (m : Model) : Source.Expr := OpenCall.afterG m.cell m.call false

@[expose] def Model.atGT (m : Model) : Source.Expr := seq (callExpr "g" m.argGT) m.restGT
@[expose] def Model.atGS (m : Model) : Source.Expr := seq (callExpr "g" m.argGS) m.restGS

/-- The static part of the call interpretation and the disjoint write
policy used at the activation boundary. -/
structure RelatedPrograms (m : Model) : Prop where
  tables : Callee.ProgramRel m.targetProgram m.sourceProgram m.allowed m.scalarRel m.resultRel
  argsF : m.resultRel m.argFT m.argFS
  argsG : m.resultRel m.argGT m.argGS
  otherBlock : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1
  zero : m.scalarRel (.integer 0) (.integer 0)

structure Active (m : Model) (t s : Sparse.State) : Prop where
  world : Callee.World m.allowed m.scalarRel m.activeView m.owners m.call m.tag
    m.cell.location m.loc .active t s
  owned : ProtectedScalar m.activeView m.owners s m.call m.tag m.loc
  cleanup : LocalCleanup t s m.loc m.cell.location m.cell.tag
  zero : t.heap m.loc = some (.integer 0)
  size : m.cell.size = 1

structure PostExit (m : Model) (t s : Sparse.State) : Prop where
  related : StateRel m.scalarRel m.publicView ((m.owners.emptyPayload m.call).erase m.call) t s
  publicByte : PublicAt m.scalarRel t.heap s.heap m.loc
  targetEnded : m.call ∉ t.calls
  sourceEnded : m.call ∉ s.calls

abbrev Slot := Thread × Sparse.State

/-- The four target activation expressions, indexed by steps remaining. -/
inductive ActivationExpr (cell : Sparse.Place) (rest : Source.Expr) : Nat → Thread → Prop where
  | copy : ActivationExpr cell rest 4
      (.inl (seq (.write (.deref (.copy (.place cell)) 1) (.val [.integer 0])) rest))
  | deref (v : Sparse.Value) : ActivationExpr cell rest 3
      (.inl (seq (.write (.deref (.val v) 1) (.val [.integer 0])) rest))
  | write (p : Sparse.Place) : ActivationExpr cell rest 2
      (.inl (seq (Callee.store p (.integer 0)) rest))
  | bind : ActivationExpr cell rest 1 (.inl (seq (.val [.poison]) rest))
  | done : ActivationExpr cell rest 0 (.inl rest)

@[expose] def afterFree (call : CallId) : Source.Expr := seq (.val [.poison]) (exit call)

/-- Phase evidence for one slot. Publication keeps the runtime protector
and an owned empty payload. The actual exit removes the call token. -/
inductive PhaseUsing (m : Model) (pending : Source.Expr → Source.Expr → Prop) : Slot → Slot → Prop where
  | reserved {eT eS : Source.Expr} {t s : Sparse.State} :
      pending eT eS →
      Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location
        m.loc (.reserved false) t s →
      Activation.Site m.cell m.loc m.root m.via m.call t s →
      PhaseUsing m pending (.inl (seq eT m.restFT), t) (.inl (seq eS m.restFS), s)
  | activating {n : Nat} {t s : Slot} {endT endS : Sparse.State} :
      ActivationExpr m.cell m.atGT (n + 1) t.1 →
      Concurrent.LocalSteps (Activation.TraceStep m.targetProgram m.cell m.loc) (n + 1) t.1 t.2 (.inl m.atGT) endT →
      Concurrent.LocalSteps (Activation.TraceStep m.sourceProgram m.cell m.loc) (n + 1) s.1 s.2 (.inl m.atGS) endS →
      Active m endT endS → PhaseUsing m pending t s
  | active {eT eS : Source.Expr} {t s : Sparse.State} :
      pending eT eS →
      Active m t s → PhaseUsing m pending (.inl (seq eT m.restGT), t) (.inl (seq eS m.restGS), s)
  | cleanup {t s : Sparse.State} :
      Active m t s → PhaseUsing m pending (asThread m.restGT, t) (asThread m.restGS, s)
  | published {t s : Sparse.State} :
      StateRel m.scalarRel m.publicView (m.owners.emptyPayload m.call) t s →
      Published m.scalarRel (m.owners.emptyPayload m.call) t s m.call m.loc →
      Source.StateWF s → ActivatedRetag s m.call m.tag m.loc →
      PhaseUsing m pending (.inl (afterFree m.call), t) (.inl (afterFree m.call), s)
  | exit {t s : Sparse.State} :
      StateRel m.scalarRel m.publicView (m.owners.emptyPayload m.call) t s →
      Published m.scalarRel (m.owners.emptyPayload m.call) t s m.call m.loc →
      Source.StateWF s → ActivatedRetag s m.call m.tag m.loc →
      PhaseUsing m pending (.inl (Example18.exit m.call), t) (.inl (Example18.exit m.call), s)
  | ended {t s : Sparse.State} :
      PostExit m t s → PhaseUsing m pending (.inl afterExit, t) (.inl afterExit, s)
  | returned {t s : Sparse.State} :
      PostExit m t s → PhaseUsing m pending (.inr (.val []), t) (.inr (.val []), s)

abbrev Phase (m : Model) := PhaseUsing m (Callee.Pending m.allowed m.scalarRel m.resultRel)

/-- The call-free publication, cleanup and return phases. Their steps
are independent of any certification of the installed callees. -/
inductive CleanupPhase (m : Model) : Slot → Slot → Prop where
  | cleanup {t s : Sparse.State} :
      Active m t s → CleanupPhase m (asThread m.restGT, t) (asThread m.restGS, s)
  | published {t s : Sparse.State} :
      StateRel m.scalarRel m.publicView (m.owners.emptyPayload m.call) t s →
      Published m.scalarRel (m.owners.emptyPayload m.call) t s m.call m.loc →
      Source.StateWF s → ActivatedRetag s m.call m.tag m.loc →
      CleanupPhase m (.inl (afterFree m.call), t) (.inl (afterFree m.call), s)
  | exit {t s : Sparse.State} :
      StateRel m.scalarRel m.publicView (m.owners.emptyPayload m.call) t s →
      Published m.scalarRel (m.owners.emptyPayload m.call) t s m.call m.loc →
      Source.StateWF s → ActivatedRetag s m.call m.tag m.loc →
      CleanupPhase m (.inl (Example18.exit m.call), t) (.inl (Example18.exit m.call), s)
  | ended {t s : Sparse.State} :
      PostExit m t s → CleanupPhase m (.inl afterExit, t) (.inl afterExit, s)
  | returned {t s : Sparse.State} :
      PostExit m t s → CleanupPhase m (.inr (.val []), t) (.inr (.val []), s)


abbrev PackedExpr := Source.Expr × Sparse.State
abbrev PackedResult := Source.Result × Sparse.State
abbrev PackedThread := Concurrent.Thread PackedExpr PackedResult
abbrev PackedPool := Concurrent.Pool PackedExpr PackedResult Unit

@[expose] def pack (a : Slot) : PackedThread :=
  match a.1 with
  | .inl e => .inl (e, a.2)
  | .inr r => .inr (r, a.2)

@[expose] def unpack : PackedThread → Slot
  | .inl (e, s) => (.inl e, s)
  | .inr (r, s) => (.inr r, s)

@[expose] def runtimePool (a : Slot) : Pool := ⟨[a.1], a.2⟩

@[expose] def packedPool (a : Slot) : PackedPool := ⟨[pack a], ()⟩

/-- Place the sparse state in the only slot. The transition is the original
primitive transition including its exact successor state. -/
@[expose] def PackedStep (program : Program) : Concurrent.Step PackedExpr PackedResult Unit :=
  fun _ e next _ => ∃ thread s, Activation.Step program e.2 e.1 thread s ∧ next = pack (thread, s)

@[expose] def Observe (m : Model) (t s : PackedResult) : Prop :=
  t.1 = .val [] ∧ s.1 = .val [] ∧ PostExit m t.2 s.2

@[expose] def entryT (m : Model) (s : Sparse.State) : Slot :=
  (.inl (seq (callExpr "f" m.argFT) m.restFT), s)

@[expose] def entryS (m : Model) (s : Sparse.State) : Slot :=
  (.inl (seq (callExpr "f" m.argFS) m.restFS), s)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
