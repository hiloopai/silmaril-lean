module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
open Callee.Read.Scoped.Protected.Nested (freshScope acquiredState)
open PhaseScheduler (Model)
open OpenCall (seq)
open Concurrent (LocalSteps)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body (dispatch_head dispatch bind_head)

/-- Select the ten actual target caller redexes leading to the two-live
state. The client uses the pool matcher for the source selections. -/
theorem to_both_live {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {t s : Sparse.State} (programs : Programs m outer inner reads) (before : BeforeBoth m outer inner reads t s) :
    let a := freshScope s outer.location outer.old outer.root
    let afterT := acquiredState a t
    let afterS := acquiredState a s
    let b := freshScope afterS inner.location inner.old inner.root
    let currentT := acquiredState b afterT
    let currentS := acquiredState b afterS
    LocalSteps (Scheduled.Step m.targetProgram) 10 (PhaseScheduler.entryT m t).1 t
      (.inl (seq (seq (.val [.pointer inner.location b.via]) (closeInner inner a.call b.call)) m.restFT)) currentT ∧
    Callee.Read.Scoped.Protected.Nested.Live m a b currentT currentS := by
  let a := freshScope s outer.location outer.old outer.root
  let afterT := acquiredState a t
  let afterS := acquiredState a s
  let b := freshScope afterS inner.location inner.old inner.root
  let afterOuter := innerEntry inner (.val [.callId a.call])
  let afterInner := closeInner inner a.call b.call
  let rest := Source.Frame.letRhs none m.restFT
  let openOuter := Source.Frame.letRhs (some "outerId") (outerBody inner (.var "outerId"))
  let openInner := Source.Frame.letRhs (some "innerId") (innerBody inner (.val [.callId a.call]) (.var "innerId"))
  obtain ⟨⟨openedOuter, _, _⟩, ⟨taggedOuter, _, _, _⟩, ⟨openedInner, _, _⟩, ⟨taggedInner, _, _, _⟩, live⟩ :=
    Callee.Read.Scoped.Protected.Nested.acquire_both before.outer.parent.held.world before.outer.parent.held.targetWF
      before.outer.site before.inner programs.apart before.outer.bounds [openOuter, rest] []
      [.letRhs none afterOuter, rest] [] [openInner, rest] [] [.letRhs none afterInner, rest] []
  obtain ⟨_, _, atF, _, bodyF, _⟩ := programs.f
  have callF := dispatch_head (s := t) (arg := m.argFT) atF
  rw [bodyF] at callF
  obtain ⟨_, _, lookupOuter, _, applyOuter⟩ := programs.outerHelper
  have outerCall := dispatch (s := initCall t) (rest := afterOuter) (arg := .val [.callId a.call]) lookupOuter
  rw [(applyOuter a.call).1] at outerCall
  obtain ⟨_, _, lookupInner, _, applyInner⟩ := programs.innerHelper
  have innerCall := dispatch (s := initCall afterT) (rest := afterInner) (arg := .val [.callId b.call]) lookupInner
  rw [(applyInner b.call).1] at innerCall
  have discardOuter := bind_head (program := m.targetProgram) (s := afterT)
    (binder := none) (body := afterOuter) (v := .pointer outer.location a.via)
  exact ⟨.cons (checked [rest] callF).1
    (.cons openedOuter (.cons (checked [rest] (bind_outer (initCall t) inner a.call)).1
      (.cons (checked [rest] outerCall).1 (.cons taggedOuter (.cons (checked [rest] discardOuter).1
        (.cons openedInner (.cons (checked [rest] (bind_inner (initCall afterT) inner a.call b.call)).1
          (.cons (checked [rest] innerCall).1 (.cons taggedInner .refl))))))))), live⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
