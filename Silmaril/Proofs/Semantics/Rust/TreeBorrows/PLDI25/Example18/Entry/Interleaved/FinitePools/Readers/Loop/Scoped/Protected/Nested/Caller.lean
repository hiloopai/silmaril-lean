module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (PhysicalCallerFor)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer (Separate)
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected (ByteRead)
open OpenCall (overwrite)
open Concurrent (PoolSafe)

private theorem overwrite_site {m : Model} {site : Reborrow} {t s : Sparse.State}
    {p : Sparse.Place} {v w oldS : Sparse.Scalar}
    (held : reborrowSite site m t s) (atS : s.heap p.location = some oldS) :
    reborrowSite site m (overwrite t p.location v) (overwrite s p.location w) :=
  { held with allocated := (OpenCall.overwrite_domain atS w site.location).trans held.allocated }

private theorem overwrite_byte {m : Model} {loc : Location} {tag : Sparse.NumericTag} {t s : Sparse.State}
    {p : Sparse.Place} {v w : Sparse.Scalar} (apart : p.location.1 ≠ loc.1)
    (held : ByteRead m loc tag t s) : ByteRead m loc tag (overwrite t p.location v) (overwrite s p.location w) := by
  have different : loc ≠ p.location := fun equal => apart (congrArg Prod.fst equal.symm)
  obtain ⟨a, b, related, heapT, heapS, accessT, accessS⟩ := held
  exact ⟨a, b, related, by simpa [overwrite, different] using heapT, by simpa [overwrite, different] using heapS,
    accessT, accessS⟩

private theorem overwrite_outer {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {a : CallId} {x : Sparse.NumericTag} {t s : Sparse.State} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (apart : Away outer inner p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS)
    (held : OuterOnly m outer inner reads a x t s) :
    OuterOnly m outer inner reads a x (overwrite t p.location v) (overwrite s p.location w) :=
  ⟨Protected.overwrite_live held.outer sep apart.1 values atT atS, overwrite_site held.inner atS, held.bounds⟩

private theorem overwrite_open_inner {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop}
    {a b : CallId} {x : Sparse.NumericTag} {t s : Sparse.State} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (apart : Away outer inner p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS)
    (held : OpenInner m outer inner reads a x b t s) :
    OpenInner m outer inner reads a x b (overwrite t p.location v) (overwrite s p.location w) := by
  cases held with
  | @opened beforeT beforeS before =>
    exact .opened (overwrite_outer (t := beforeT) (s := beforeS) sep apart values atT atS before)

theorem overwrite_local {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop} {t s : Slot}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar} (apart : Away outer inner p)
    (sep : Separate m p) (values : m.scalarRel v w)
    (atT : t.2.heap p.location = some oldT) (atS : s.2.heap p.location = some oldS)
    (phase : Local m outer inner reads t s) :
    Local m outer inner reads (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  cases phase with
  | dispatch held =>
    exact .dispatch ⟨Protected.overwrite_before sep values atT atS held.outer, overwrite_site held.inner atS⟩
  | opening held =>
    exact .opening ⟨Protected.overwrite_before sep values atT atS held.outer, overwrite_site held.inner atS⟩
  | bindOuter held =>
    exact .bindOuter ⟨Protected.overwrite_empty sep values atT atS held.outer, overwrite_site held.inner atS⟩
  | retagOuter stage held =>
    exact .retagOuter stage ⟨Protected.overwrite_empty sep values atT atS held.outer, overwrite_site held.inner atS⟩
  | outerOnly stage held => exact .outerOnly stage (overwrite_outer sep apart values atT atS held)
  | bindInner held => exact .bindInner (overwrite_open_inner sep apart values atT atS held)
  | retagInner stage held => exact .retagInner stage (overwrite_open_inner sep apart values atT atS held)
  | @both a b x y _ _ _ stage held =>
    have peer : Callee.Read.Scoped.Protected.Stack.PeerSite m
        [reborrowScope inner b y, reborrowScope outer a x] p := by
      refine ⟨sep, ?_⟩
      intro scope member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact apart.2
      · exact apart.1
    exact .both stage ⟨Callee.Read.Scoped.Protected.Stack.overwrite_held held.held peer values atT atS,
      Protected.overwrite_live held.afterInner sep apart.1 values atT atS⟩
  | closingOuter stage held =>
    exact .closingOuter stage ⟨Protected.overwrite_live held.outer sep apart.1 values atT atS,
      overwrite_byte apart.2 held.resumed⟩
  | resumed stage held =>
    exact .resumed stage ⟨Readers.overwrite_reserved_sites sep values atT atS held.parent, overwrite_byte apart.2 held.byte⟩
  | result loaded held => exact .result loaded (Readers.overwrite_reserved_sites sep values atT atS held)

theorem caller {m : Model} {outer inner : Reborrow} {reads : Sparse.Place → Prop} (programs : Programs m outer inner reads) :
    PhysicalCallerFor m (Phase m outer inner reads) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
      (Away outer inner) := by
  let tail := Scoped.tail_caller (placesF := reads) programs.g programs.storeSite programs.zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ phase running safe
    rcases phase with localPhase | after
    · obtain ⟨_, atS⟩ := source_running localPhase
      obtain ⟨_, _, _, _, step, _⟩ := advance programs localPhase running atS
      exact ⟨_, _, step⟩
    · exact tail.progress after running safe
  · intro _ _ _ _ _ phase running safe actual
    rcases phase with localPhase | after
    · obtain ⟨_, atS⟩ := source_running localPhase
      obtain ⟨_, _, _, _, _, unique, source, linked, keep⟩ := advance programs localPhase running atS
      obtain ⟨rfl, rfl⟩ := unique actual
      exact ⟨1, _, _, atS.symm ▸ .cons source .refl, linked, nofun, fun p apart _ _ _ => keep p apart⟩
    · obtain ⟨n, peer, s', run, next, rank, keep⟩ := tail.step after running safe actual
      exact ⟨n, peer, s', run, .inr next, rank, fun p _ => keep p trivial⟩
  · intro _ _ _ _ _ _ _ apart policy values atT atS phase
    rcases phase with localPhase | after
    · exact .inl (overwrite_local apart policy.toSeparate values atT atS localPhase)
    · exact .inr (tail.overwrite trivial policy values atT atS after)
  · intro _ _ _ phase result
    rcases phase with localPhase | after
    · cases localPhase <;> cases result
    · exact tail.returned after result

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested
