module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.World
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (PhysicalCallerFor)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Reborrow)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer (Policy)
open OpenCall (overwrite)
open Concurrent (PoolSafe)

private theorem overwrite_local {m : Model} {path : Path} {borrow : Reborrow} {reads : Sparse.Place → Prop} {t s : Slot}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar} (apart : p.location.1 ≠ borrow.location.1)
    (policy : Policy m p) (values : m.scalarRel v w)
    (atT : t.2.heap p.location = some oldT) (atS : s.2.heap p.location = some oldS)
    (localPhase : Local m path borrow reads t s) :
    Local m path borrow reads (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  cases localPhase with
  | dispatch held => exact .dispatch (overwrite_before policy.toSeparate values atT atS held)
  | opening held => exact .opening (overwrite_before policy.toSeparate values atT atS held)
  | empty stage held => exact .empty stage (overwrite_empty policy.toSeparate values atT atS held)
  | live stage held => exact .live stage (overwrite_live held policy.toSeparate apart values atT atS)
  | @resumed child via _ _ _ stage held =>
    have different : borrow.location ≠ p.location := fun eq => apart (congrArg Prod.fst eq.symm)
    obtain ⟨a, b, relation, heapT, heapS, accessT, accessS⟩ := held.byte
    exact .resumed (child := child) (via := via) stage ⟨Readers.overwrite_reserved_sites policy.toSeparate values atT atS held.parent,
      ⟨a, b, relation, by simpa [overwrite, different] using heapT, by simpa [overwrite, different] using heapS,
        accessT, accessS⟩,
      ⟨held.released.targetEnded, held.released.sourceEnded, held.released.targetInactive, held.released.sourceInactive⟩⟩
  | result loaded held => exact .result loaded (Readers.overwrite_reserved_sites policy.toSeparate values atT atS held)

theorem caller {m : Model} {path : Path} {borrow : Reborrow} {reads : Sparse.Place → Prop} (programs : Programs m path borrow reads) :
    PhysicalCallerFor m (Phase m path borrow reads) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
      (fun p => p.location.1 ≠ borrow.location.1) := by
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
    · exact .inl (overwrite_local apart policy values atT atS localPhase)
    · exact .inr (tail.overwrite trivial policy values atT atS after)
  · intro _ _ _ phase result
    rcases phase with localPhase | after
    · cases localPhase <;> cases result
    · exact tail.returned after result

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Resumed
