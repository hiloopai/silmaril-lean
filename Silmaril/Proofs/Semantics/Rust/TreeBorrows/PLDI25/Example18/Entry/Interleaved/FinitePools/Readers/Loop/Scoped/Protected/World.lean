module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.ReadStep
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Phase
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected (Live Site ParentMemory)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (Separate)
open OpenCall (overwrite)

theorem open_frame {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop} {t s : Sparse.State}
    (held : Before m borrow reads t s) (framesT framesS : List Source.Frame) :
    Scheduled.Step m.targetProgram t (Source.fill framesT .initCall)
      (asThread (Source.fill framesT (.val [.callId s.nextCall]))) (initCall t) ∧
    (∀ {next after}, Scheduled.Step m.targetProgram t (Source.fill framesT .initCall) next after →
      next = asThread (Source.fill framesT (.val [.callId s.nextCall])) ∧ after = initCall t) ∧
    Scheduled.Step m.sourceProgram s (Source.fill framesS .initCall)
      (asThread (Source.fill framesS (.val [.callId s.nextCall]))) (initCall s) ∧
    EmptyFrame m borrow reads s.nextCall (initCall t) (initCall s) := by
  obtain ⟨target, unique, source, opened, wf⟩ := Scoped.open_frame_with_wf held.parent framesT framesS
  let site := held.site
  exact ⟨target, unique, source, opened, wf,
    ⟨site.referent, site.cell, site.publicByte, site.allocated, site.target, site.source, site.tag, site.otherStores⟩,
    held.bounds⟩

private theorem retag_parent {m : Model} {borrow : Reborrow} {child : CallId} {s : Sparse.State}
    (outside : borrow.location.1 ≠ m.loc.1) (cell : borrow.location.1 ≠ m.cell.location.1) :
    ParentMemory m (closed s child) (closed (retagRoot s borrow.location borrow.old child borrow.root) child) :=
  ⟨by simp [closed, retagRoot, replaceBlock, outside.symm],
    by simp [closed, retagRoot, replaceBlock, cell.symm], fun _ => rfl⟩

theorem acquired_frame_for {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {t s : Sparse.State}
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (before : EmptyFrame m borrow reads child t s)
    (live : Live m borrow.location borrow.old s.nextTag child borrow.root
      (retagRoot t borrow.location borrow.old child borrow.root) (retagRoot s borrow.location borrow.old child borrow.root)) :
    LiveFrame m borrow reads child s.nextTag
      (retagRoot t borrow.location borrow.old child borrow.root) (retagRoot s borrow.location borrow.old child borrow.root) := by
  obtain ⟨_, _, _, parent, wf, _, _⟩ := Callee.Read.Scoped.Protected.close live [] []
  exact ⟨live, fun p hp => Callee.Read.Scoped.Protected.retag_read before.frame.world (readApart p hp) (before.frame.reads p hp),
    Callee.Read.Scoped.Protected.resume_reserved before.frame.parent.held parent wf
      (retag_parent before.site.referent before.site.cell) (retag_parent before.site.referent before.site.cell)⟩

theorem acquired_frame {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {t s : Sparse.State} (programs : Programs m borrow reads)
    (before : EmptyFrame m borrow reads child t s)
    (live : Live m borrow.location borrow.old s.nextTag child borrow.root
      (retagRoot t borrow.location borrow.old child borrow.root) (retagRoot s borrow.location borrow.old child borrow.root)) :
    LiveFrame m borrow reads child s.nextTag
      (retagRoot t borrow.location borrow.old child borrow.root) (retagRoot s borrow.location borrow.old child borrow.root) :=
  acquired_frame_for programs.readSite before live

theorem closed_frame_for {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {via : Sparse.NumericTag} {t s : Sparse.State}
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1) (live : LiveFrame m borrow reads child via t s) :
    Ready m reads (closed t child) (closed s child) := by
  have keeps p hp := Callee.Read.Scoped.Protected.close_read live.world (readApart p hp) (live.reads p hp)
  exact ⟨live.parent, keeps, keeps⟩

theorem closed_frame {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {via : Sparse.NumericTag} {t s : Sparse.State}
    (programs : Programs m borrow reads) (live : LiveFrame m borrow reads child via t s) :
    Ready m reads (closed t child) (closed s child) :=
  closed_frame_for programs.readSite live

private theorem overwrite_site {m : Model} {loc : Location} {old : Sparse.NumericTag} {root : Sparse.Item}
    {t s : Sparse.State} {p : Sparse.Place} {v w oldS : Sparse.Scalar}
    (site : Site m loc old root t s) (atS : s.heap p.location = some oldS) :
    Site m loc old root (overwrite t p.location v) (overwrite s p.location w) :=
  { site with allocated := (OpenCall.overwrite_domain atS w loc).trans site.allocated }

theorem overwrite_before {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop} {t s : Sparse.State}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS)
    (held : Before m borrow reads t s) :
    Before m borrow reads (overwrite t p.location v) (overwrite s p.location w) :=
  ⟨Readers.overwrite_reserved_sites sep values atT atS held.parent, overwrite_site held.site atS, held.bounds⟩

theorem overwrite_empty {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {t s : Sparse.State} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS)
    (held : EmptyFrame m borrow reads child t s) :
    EmptyFrame m borrow reads child (overwrite t p.location v) (overwrite s p.location w) :=
  ⟨Scoped.overwrite_open sep values atT atS held.frame, OpenCall.overwrite_wf held.targetWF atT,
    overwrite_site held.site atS, held.bounds⟩

theorem overwrite_live {m : Model} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {child : CallId} {via : Sparse.NumericTag} {t s : Sparse.State}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (held : LiveFrame m borrow reads child via t s) (sep : Separate m p) (outside : p.location.1 ≠ borrow.location.1)
    (values : m.scalarRel v w) (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS) :
    LiveFrame m borrow reads child via (overwrite t p.location v) (overwrite s p.location w) :=
  ⟨Callee.Read.Scoped.Protected.overwrite_live held.world sep outside values atT atS,
    fun q hq => Readers.overwrite_read atT atS (held.reads q hq),
    Aliases.overwrite_reserved_separate (t := closed t child) (s := closed s child) sep values atT atS held.parent⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected
