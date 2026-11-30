module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.World

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected (Site Live ParentMemory)
open Callee.Read.Scoped.Protected.Nested (Scope)
open PhaseScheduler (Model)

theorem init_site {m : Model} {site : Reborrow} {t s : Sparse.State}
    (before : reborrowSite site m t s) :
    reborrowSite site m (initCall t) (initCall s) :=
  ⟨before.referent, before.cell, before.publicByte, before.allocated, before.target,
    before.source, before.tag, before.otherStores⟩

theorem retag_site {m : Model} {site tagSite : Reborrow} {t s : Sparse.State} {call : CallId}
    (before : reborrowSite site m t s) (apart : site.location.1 ≠ tagSite.location.1) :
    reborrowSite site m (retagRoot t tagSite.location tagSite.old call tagSite.root)
      (retagRoot s tagSite.location tagSite.old call tagSite.root) :=
  { before with
    target := by simpa [retagRoot, replaceBlock, apart] using before.target
    source := by simpa [retagRoot, replaceBlock, apart] using before.source }

theorem owners_next {owners : CallMap} {tag : Sparse.NumericTag} (bound : OwnersBelow owners tag) :
    OwnersBelow owners (tag + 1) := by
  intro c payload path loc lookup member
  obtain ⟨last, ends, less⟩ := bound c payload path loc lookup member
  exact ⟨last, ends, Nat.lt_succ_of_lt less⟩

private theorem inner_site {m : Model} {outer inner : Reborrow} {a : CallId} {x : Sparse.NumericTag}
    {t s : Sparse.State} (site : reborrowSite inner m t s) (apart : inner.location.1 ≠ outer.location.1) :
    reborrowSite inner ((reborrowScope outer a x).model m) t s :=
  { site with
    publicByte := by
      intro h
      exact (Callee.Read.Scoped.Protected.private_or_site h).elim site.publicByte
        (fun eq => apart (congrArg Prod.fst eq)) }

private theorem parent_memory {m : Model} {outerCall innerCall : CallId} {inner : Reborrow} {s : Sparse.State}
    (refApart : inner.location.1 ≠ m.loc.1) (cellApart : inner.location.1 ≠ m.cell.location.1) :
    ParentMemory m (closed s outerCall)
      (closed (closed (retagRoot (initCall s) inner.location inner.old innerCall inner.root) innerCall) outerCall) :=
  ⟨by simp [closed, retagRoot, initCall, replaceBlock, refApart.symm],
    by simp [closed, retagRoot, initCall, replaceBlock, cellApart.symm], fun _ => rfl⟩

theorem both_frame {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {a : CallId} {x : Sparse.NumericTag} {t s : Sparse.State}
    (programs : Programs m outer inner reads) (before : OuterOnly m outer inner reads a x t s)
    (held : Example18.Callee.Read.Scoped.Protected.Stack.Held m
      [reborrowScope inner s.nextCall s.nextTag, reborrowScope outer a x]
      (retagRoot (initCall t) inner.location inner.old s.nextCall inner.root)
      (retagRoot (initCall s) inner.location inner.old s.nextCall inner.root)) :
    BothLive m outer inner reads a s.nextCall x s.nextTag
      (retagRoot (initCall t) inner.location inner.old s.nextCall inner.root)
      (retagRoot (initCall s) inner.location inner.old s.nextCall inner.root) := by
  let base := (reborrowScope outer a x).model m
  have live := Callee.Read.Scoped.Protected.Stack.to_two held
  obtain ⟨_, _, _, empty, _, _, _⟩ := Callee.Read.Scoped.Protected.open_child (m := base)
    before.outer.world.world before.outer.world.targetWF (inner_site before.inner programs.apart) [] []
  have outsideReads p hp :=
    Callee.Read.Scoped.Protected.close_read live.innerLive (programs.readSite p hp).2
      (Callee.Read.Scoped.Protected.retag_read empty (p := p) (programs.readSite p hp).2
        (Callee.Read.Scoped.open_read before.outer.world.targetWF
          before.outer.world.world.framed.wf (before.outer.reads p hp)))
  obtain ⟨_, _, _, restored, wf, _, _⟩ := Callee.Read.Scoped.Protected.close live.outerAfter [] []
  exact ⟨held, ⟨live.outerAfter, outsideReads,
    Callee.Read.Scoped.Protected.resume_reserved before.outer.parent restored wf
      (parent_memory before.inner.referent before.inner.cell)
      (parent_memory before.inner.referent before.inner.cell)⟩⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
