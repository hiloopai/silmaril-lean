module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (pool)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected.Nested (Scope acquiredState)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (StablePermit)
open OpenCall (seq)
open Concurrent (LocalSteps PoolSteps)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body (dispatch bind_head dispatch_head)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy (append_steps)

private theorem push_run {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {scopes : List Scope} {node : ScopeSite} {todo : List ScopeSite} {t s : Sparse.State}
    (programs : ScopePrograms m plan reads) (before : Frame m plan reads scopes (node :: todo) t s) :
    let top := node.site.fresh s
    LocalSteps (Scheduled.Step m.targetProgram) 5
      (.inl (Source.fill (frames scopes m.restFT) (body (node :: todo)))) t
      (.inl (Source.fill (frames (top :: scopes) m.restFT) (body todo))) (acquiredState top t) ∧
    Frame m plan reads (top :: scopes) todo (acquiredState top t) (acquiredState top s) := by
  let top := node.site.fresh s
  let k := frames scopes m.restFT
  let next := continuation (.val [.callId top.call]) (body todo)
  let openFrame := Source.Frame.letRhs (some "scopeId") (withId node (body todo) (.var "scopeId"))
  let retagFrame := Source.Frame.letRhs none next
  obtain ⟨⟨opened, _, _⟩, pending⟩ := Callee.Read.Scoped.Protected.Stack.open_pending before.held
    (before.sites node (by simp)) (before.fresh node (by simp)) (openFrame :: k) []
  obtain ⟨⟨retagged, _, _, _⟩, held⟩ :=
    Callee.Read.Scoped.Protected.Stack.retag_pending pending (retagFrame :: k) []
  have bound := (checked k (bind_id (program := m.targetProgram) (initCall t) node todo top.call)).1
  obtain ⟨_, _, installed, _, applies⟩ := programs.helpers node (before.upcoming node (by simp))
  have helper := dispatch (s := initCall t) (rest := next) (arg := .val [.callId top.call]) installed
  rw [(applies top.call).1] at helper
  have invoked := (checked k helper).1
  have discard := (checked k (bind_head (s := acquiredState top t)
    (v := .pointer top.location top.via) (binder := none) (body := next) (program := m.targetProgram))).1
  rw [running_cons openFrame] at opened
  rw [running_here scopes m.restFT] at bound invoked discard
  rw [running_cons retagFrame] at retagged
  exact ⟨.cons opened (.cons bound (.cons invoked (.cons retagged (.cons discard .refl)))),
    after_retag programs.readSite before held⟩

theorem open_plan_using {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {scopes : List Scope} {todo : List ScopeSite} {t s : Sparse.State}
    (programs : ScopePrograms m plan reads) (before : Frame m plan reads scopes todo t s)
    {p : Sparse.Place} (permit : StablePermit p t) (apart : Away plan p) (peer : Thread) :
    ∃ live t' s', live.length = scopes.length + todo.length ∧
      Frame m plan reads live [] t' s' ∧ StablePermit p t' ∧
      PoolSteps (Scheduled.Step m.targetProgram)
        (pool (.inl (Source.fill (frames scopes m.restFT) (body todo)), t) [peer])
        (List.replicate (todo.length * 5) 0)
        (pool (.inl (Source.fill (frames live m.restFT) (body [])), t') [peer]) := by
  induction todo generalizing scopes t s with
  | nil => exact ⟨scopes, t, s, by simp, before, permit, .refl⟩
  | cons node todo ih =>
    obtain ⟨first, after⟩ := push_run programs before
    have permitNext := Callee.Read.Scoped.Protected.Stack.permit_push
      (scope := node.site.fresh s) (apart node (before.upcoming node (by simp))) permit
    obtain ⟨live, t', s', count, final, pFinal, run⟩ := ih after permitNext
    have step := first.toPool (i := 0) (pool := pool (.inl (Source.fill (frames scopes m.restFT) (body (node :: todo))), t) [peer]) rfl
    have all := append_steps step run
    have count' : live.length = scopes.length + (node :: todo).length := by
      simp only [List.length_cons] at count ⊢
      omega
    have schedule : List.replicate 5 0 ++ List.replicate (todo.length * 5) 0 =
        List.replicate ((node :: todo).length * 5) 0 := by
      rw [List.replicate_append_replicate, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ⟨live, t', s', count', final, pFinal, schedule ▸ all⟩

private theorem close_run {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {top : Scope} {scopes : List Scope} {t s : Sparse.State}
    (before : Frame m plan reads (top :: scopes) [] t s) :
    LocalSteps (Scheduled.Step m.targetProgram) 3
      (.inl (Source.fill (frames (top :: scopes) m.restFT) (body []))) t
      (.inl (Source.fill (frames scopes m.restFT) (body []))) (closed t top.call) ∧
    Frame m plan reads scopes [] (closed t top.call) (closed s top.call) := by
  let k := frames scopes m.restFT
  let frame := Source.Frame.letRhs none (.val [.poison])
  have move := (checked k (bind_head (program := m.targetProgram) (s := t) (v := .poison)
    (binder := none) (body := closeWith (.val [.callId top.call])))).1
  obtain ⟨⟨closedStep, _, _, _, _, _, _⟩, tail⟩ :=
    Callee.Read.Scoped.Protected.Stack.pop before.held (frame :: k) []
  have discard := (checked k (bind_head (s := closed t top.call) (v := .poison)
    (binder := none) (body := body []) (program := m.targetProgram))).1
  rw [running_here scopes m.restFT] at move discard
  rw [running_cons frame] at closedStep
  exact ⟨.cons move (.cons closedStep (.cons discard .refl)), after_close before tail⟩

theorem close_plan {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {scopes : List Scope} {t s : Sparse.State} (before : Frame m plan reads scopes [] t s) (peer : Thread) :
    let t' := Callee.Read.Scoped.Protected.Stack.unwindState t scopes
    let s' := Callee.Read.Scoped.Protected.Stack.unwindState s scopes
    Frame m plan reads [] [] t' s' ∧
      PoolSteps (Scheduled.Step m.targetProgram)
        (pool (.inl (Source.fill (frames scopes m.restFT) (body [])), t) [peer])
        (List.replicate (scopes.length * 3 + 1) 0) (pool (asThread m.restFT, t') [peer]) := by
  induction scopes generalizing t s with
  | nil =>
    have discard := (checked [] (bind_head (program := m.targetProgram) (s := t) (v := .poison)
      (binder := none) (body := m.restFT))).1
    exact ⟨before, .cons (.run (i := 0) rfl discard) .refl⟩
  | cons top tail ih =>
    obtain ⟨first, after⟩ := close_run before
    obtain ⟨restored, run⟩ := ih after
    have step := first.toPool (i := 0) (pool := pool (.inl (Source.fill (frames (top :: tail) m.restFT) (body [])), t) [peer]) rfl
    have all := append_steps step run
    have schedule : List.replicate 3 0 ++ List.replicate (tail.length * 3 + 1) 0 =
        List.replicate ((top :: tail).length * 3 + 1) 0 := by
      rw [List.replicate_append_replicate, List.length_cons, Nat.succ_mul]
      congr 1
      omega
    exact ⟨restored, schedule ▸ all⟩

theorem dispatch_f_using {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} (programs : ScopePrograms m plan reads)
    (t : Sparse.State) :
    Scheduled.Step m.targetProgram t (seq (OpenCall.callExpr "f" m.argFT) m.restFT)
      (.inl (Source.fill (frames [] m.restFT) (body plan))) t := by
  obtain ⟨_, _, installed, _, applies, _⟩ := programs.f
  have first := dispatch_head (s := t) (arg := m.argFT) installed
  rw [applies] at first
  exact (checked [.letRhs none m.restFT] first).1

theorem open_plan {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {depth : Bool}
    {scopes : List Scope} {todo : List ScopeSite} {t s : Sparse.State}
    (programs : ProgramsAt m plan reads depth) (before : Frame m plan reads scopes todo t s)
    {p : Sparse.Place} (permit : StablePermit p t) (apart : Away plan p) (peer : Thread) :
    ∃ live t' s', live.length = scopes.length + todo.length ∧
      Frame m plan reads live [] t' s' ∧ StablePermit p t' ∧
      PoolSteps (Scheduled.Step m.targetProgram)
        (pool (.inl (Source.fill (frames scopes m.restFT) (body todo)), t) [peer])
        (List.replicate (todo.length * 5) 0)
        (pool (.inl (Source.fill (frames live m.restFT) (body [])), t') [peer]) :=
  open_plan_using programs.scopes before permit apart peer

theorem dispatch_f {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {depth : Bool} (programs : ProgramsAt m plan reads depth)
    (t : Sparse.State) :
    Scheduled.Step m.targetProgram t (seq (OpenCall.callExpr "f" m.argFT) m.restFT)
      (.inl (Source.fill (frames [] m.restFT) (body plan))) t :=
  dispatch_f_using programs.scopes t

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
