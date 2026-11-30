module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Frame

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected
open Example18.Callee.Read.Scoped.Protected.Nested (Scope freshScope acquiredState)
open Example18.Callee.Read.Scoped.Protected.Stack
open PhaseScheduler (Model)
open Entry (OwnersBelow retagRoot initCall)

private structure Install (added : Scope) (before after : Sparse.State) : Prop where
  other : ∀ b, b ≠ added.location.1 → after.blocks b = before.blocks b
  tree : after.blocks added.location.1 = some (childTree added.root added.location added.old added.via added.call)
  heap : after.heap = before.heap
  tagBound : before.nextTag ≤ after.nextTag

private theorem install_closed {add : Scope} {before after : Sparse.State} (step : Install add before after)
    (call : CallId) : Install add (closed before call) (closed after call) :=
  ⟨step.other, step.tree, step.heap, step.tagBound⟩

private theorem restore {m : Model} {scopes : List Scope} {t s : Sparse.State}
    (held : Held m scopes t s) {add : Scope} (clear : add.root.info.protector = none)
    (away : Away add.location.1 scopes) (fresh : ∀ top ∈ scopes, add.call ≠ top.call)
    {u v : Sparse.State} (changedT : Install add t u) (changedS : Install add s v)
    (newWorld : Parent (model m scopes) u v) (newWF : Source.StateWF u) :
    Held m scopes u v := by
  induction held generalizing u v with
  | nil _ _ before =>
    refine .nil newWorld newWF ?_
    intro c payload path loc own member
    obtain ⟨last, ends, less⟩ := before c payload path loc own member
    exact ⟨last, ends, Nat.lt_of_lt_of_le less changedS.tagBound⟩
  | @cons top outer t s frame apart _ ih =>
    have block := away top (by simp)
    have different := fresh top (by simp)
    obtain ⟨treeT, otherT, footT⟩ := Nested.outer_projection block changedT.other changedT.tree clear different
      frame.target frame.targetOther frame.targetFootprint
    obtain ⟨treeS, otherS, footS⟩ := Nested.outer_projection block changedS.other changedS.tree clear different
      frame.source frame.sourceOther frame.sourceFootprint
    have rebuilt : top.Live (model m outer) u v :=
      ⟨newWorld, newWF, frame.outside, frame.parent, treeT, treeS, frame.rootPath, frame.rootClear,
        frame.rootActive, otherT, otherS, footT, footS,
        by simpa [changedT.heap, changedS.heap] using frame.publicByte, frame.otherStores⟩
    obtain ⟨_, _, _, restored, wf, _, _⟩ := Callee.Read.Scoped.Protected.close rebuilt [] []
    refine .cons rebuilt apart (ih ?_ ?_ (install_closed changedT top.call) (install_closed changedS top.call) restored wf)
    · exact fun scope mem => away scope (List.mem_cons_of_mem _ mem)
    · exact fun scope mem => fresh scope (List.mem_cons_of_mem _ mem)

theorem push {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s)
    {loc : Location} {old : Sparse.NumericTag} {root : Sparse.Item} (site : Site m loc old root t s)
    (away : Away loc.1 scopes) (openT openS retagT retagS : List Source.Frame) :
    Pushes m scopes loc old root t s openT openS retagT retagS := by
  let add := freshScope s loc old root
  have visible : Site (model m scopes) loc old root t s :=
    { site with publicByte := public_after site.publicByte away }
  obtain ⟨stepT, unique, stepS, empty, wf, ready, _⟩ := Callee.Read.Scoped.Protected.open_child
    (world held) (target_wf held) visible openT openS
  have acquired := Callee.Read.Scoped.Protected.acquire empty wf ready (bounds (s := s) held) retagT retagS
  have live := acquired.2.2.2
  obtain ⟨_, _, _, restored, restoredWF, _, _⟩ := Callee.Read.Scoped.Protected.close live [] []
  have distinct (top : Scope) (member : top ∈ scopes) : add.call ≠ top.call :=
    Nat.ne_of_gt ((world held).framed.wf.metadata.callsFresh top.call (frame_at held member).2.2.2)
  have keeps (state : Sparse.State) (b : Block) (other : b ≠ loc.1) :
      (closed (acquiredState add state) add.call).blocks b = state.blocks b := by
    change b ≠ add.location.1 at other
    simp [closed, acquiredState, initCall, retagRoot, replaceBlock, other]
  have nextT : Install add t (closed (acquiredState add t) add.call) :=
    ⟨keeps t, live.target, rfl, Nat.le_succ _⟩
  have nextS : Install add s (closed (acquiredState add s) add.call) :=
    ⟨keeps s, live.source, rfl, Nat.le_succ _⟩
  exact ⟨⟨stepT, unique, stepS⟩, acquired,
    .cons live away (restore held live.rootClear away distinct nextT nextS restored restoredWF)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack
