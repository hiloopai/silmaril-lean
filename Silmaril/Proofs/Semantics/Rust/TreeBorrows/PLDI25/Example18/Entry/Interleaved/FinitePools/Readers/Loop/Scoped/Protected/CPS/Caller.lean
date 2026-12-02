module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Steps

import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (PhysicalCallerFor PhysicalCaller)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer (Separate)
open OpenCall (overwrite)
open Concurrent (PoolSafe)

private theorem overwrite_local {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Slot}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar} (apart : Away plan p)
    (sep : Separate m p) (values : m.scalarRel v w)
    (atT : t.2.heap p.location = some oldT) (atS : s.2.heap p.location = some oldS)
    (phase : Local m plan reads t s) :
    Local m plan reads (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  cases phase with
  | dispatch before => exact .dispatch (overwrite_frame before sep apart values atT atS)
  | body before => exact .body (overwrite_frame before sep apart values atT atS)
  | pending stage pending =>
    cases pending with
    | @opened beforeT beforeS before =>
      exact .pending stage (.opened (overwrite_frame (t := beforeT) (s := beforeS) before sep apart values atT atS))
  | tagged before => exact .tagged (overwrite_frame before sep apart values atT atS)
  | closing before => exact .closing (overwrite_frame before sep apart values atT atS)
  | closed before => exact .closed (overwrite_frame before sep apart values atT atS)

theorem overwrite_separate {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {pending : Source.Expr → Source.Expr → Prop} {t s : Slot}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar} (apart : Away plan p)
    (sep : Separate m p) (values : m.scalarRel v w)
    (atT : t.2.heap p.location = some oldT) (atS : s.2.heap p.location = some oldS)
    (phase : PhaseUsing m plan reads pending t s) :
    PhaseUsing m plan reads pending (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  rcases phase with localPhase | tail
  · exact .inl (overwrite_local apart sep values atT atS localPhase)
  · exact .inr (Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.overwrite_phase_separate sep values atT atS tail)

theorem caller_using {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {pending : Source.Expr → Source.Expr → Prop} (programs : ScopePrograms m plan reads)
    (tail : PhysicalCaller m (TailUsing m reads pending)
      (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))) :
    PhysicalCallerFor m (PhaseUsing m plan reads pending) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
      (Away plan) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ phase running safe
    rcases phase with localPhase | after
    · obtain ⟨_, atS⟩ := source_running localPhase
      obtain ⟨_, _, _, _, step, _⟩ := advance_using (pending := pending) programs localPhase running atS
      exact ⟨_, _, step⟩
    · exact tail.progress after running safe
  · intro _ _ _ _ _ phase running safe actual
    rcases phase with localPhase | after
    · obtain ⟨_, atS⟩ := source_running localPhase
      obtain ⟨_, _, _, _, _, unique, source, linked, keep⟩ := advance_using (pending := pending) programs localPhase running atS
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

theorem caller {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {depth : Bool}
    (programs : ProgramsAt m plan reads depth) :
    PhysicalCallerFor m (PhaseAt m plan reads depth) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
      (Away plan) :=
  caller_using programs.scopes (Scoped.tail_callerAt programs.g programs.childG programs.storeSite programs.zero)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
