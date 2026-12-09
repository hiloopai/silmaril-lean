module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Trace

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
open OpenCall (overwrite overwrite_domain overwrite_rel overwrite_wf PreservesCaller)

private theorem protected_ne {m : Model} {p : Sparse.Place} (sep : Separate m p) :
    m.loc ≠ p.location :=
  fun eq => sep.protectedBlock (congrArg Prod.fst eq.symm)

private theorem pointer_ne {m : Model} {p : Sparse.Place} (sep : Separate m p) :
    m.cell.location ≠ p.location :=
  fun eq => sep.pointerBlock (congrArg Prod.fst eq.symm)

private theorem public_active {m : Model} {p : Sparse.Place} (sep : Separate m p) :
    ¬ m.activeView.privateAt m.owners p.location := by
  rintro (localAt | ⟨c, tag, payload, active, own, mem⟩)
  · exact sep.publicByte (.inl localAt)
  · rcases active with ⟨_, eq⟩ | before
    · exact protected_ne sep eq.symm
    · exact sep.publicByte (.inr ⟨c, tag, payload, before, own, mem⟩)

private theorem public_published {m : Model} {p : Sparse.Place} (sep : Separate m p)
    (owners : CallMap) (sub : ∀ {c payload}, owners c = some payload →
      payload ≠ [] → m.owners c = some payload) :
    ¬ m.publicView.privateAt owners p.location := by
  rintro (localAt | ⟨c, tag, payload, active, own, mem⟩)
  · exact sep.publicByte (.inl localAt.2)
  · exact public_active sep (.inr ⟨c, tag, payload, active.2, sub own (by
        rintro rfl
        cases mem), mem⟩)

private theorem owned_before {owners : CallMap} {call c : CallId} {payload : List (Tag × Location)}
    (lookup : owners.emptyPayload call c = some payload) (nonempty : payload ≠ []) :
    owners c = some payload := by
  by_cases eq : c = call
  · simp [CallMap.emptyPayload, eq] at lookup
    exact (nonempty lookup).elim
  · simpa [CallMap.emptyPayload, eq] using lookup

theorem public_after {m : Model} {p : Sparse.Place} (sep : Separate m p) :
    (¬ m.activeView.privateAt m.owners p.location) ∧
    (¬ m.publicView.privateAt (m.owners.emptyPayload m.call) p.location) ∧
    (¬ m.publicView.privateAt ((m.owners.emptyPayload m.call).erase m.call) p.location) := by
  refine ⟨public_active sep, public_published sep _ (fun h ne => owned_before h ne), ?_⟩
  apply public_published sep
  intro c payload own nonempty
  by_cases eq : c = m.call
  · simp [CallMap.erase, eq] at own
  · exact owned_before (by simpa [CallMap.erase, eq] using own) nonempty

private theorem retains {view : HeapletView} {owners : CallMap} {p : Sparse.Place}
    {loc : Location} {t s : Sparse.State} {v w oldT oldS : Sparse.Scalar}
    (outside : loc ≠ p.location) (publicByte : ¬ view.privateAt owners p.location)
    (allocatedT : t.heap p.location = some oldT) (allocatedS : s.heap p.location = some oldS) :
    PreservesCaller view owners loc t s (overwrite t p.location v) (overwrite s p.location w) := by
  refine ⟨?_, overwrite_domain allocatedT v, overwrite_domain allocatedS w, rfl, rfl⟩
  intro l kept
  have ne : l ≠ p.location := by
    rintro rfl
    exact kept.elim (Ne.symm outside) publicByte
  simp [overwrite, ne]

theorem overwrite_world {m : Model} {p : Sparse.Place} {view : HeapletView} {perm : Permission}
    {t s : Sparse.State} {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (allocatedT : t.heap p.location = some oldT) (allocatedS : s.heap p.location = some oldS)
    (before : Callee.World m.allowed m.scalarRel view m.owners m.call m.tag m.cell.location m.loc perm t s) :
    Callee.World m.allowed m.scalarRel view m.owners m.call m.tag m.cell.location m.loc perm
      (overwrite t p.location v) (overwrite s p.location w) := by
  refine ⟨⟨overwrite_rel before.framed.related allocatedT allocatedS values,
    overwrite_wf before.framed.wf allocatedS, { before.framed.frame with
      targetPointer := by simpa [overwrite, pointer_ne sep] using before.framed.frame.targetPointer
      sourcePointer := by simpa [overwrite, pointer_ne sep] using before.framed.frame.sourcePointer }⟩, ?_⟩
  intro place allowed
  have permit := before.writes place allowed
  exact { permit with
    allocatedT := (overwrite_domain allocatedT v place.location).trans permit.allocatedT
    allocatedS := (overwrite_domain allocatedS w place.location).trans permit.allocatedS }

theorem overwrite_active {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (allocatedT : t.heap p.location = some oldT) (allocatedS : s.heap p.location = some oldS)
    (before : Active m t s) :
    Active m (overwrite t p.location v) (overwrite s p.location w) := by
  have kept := retains (v := v) (w := w) (protected_ne sep) (public_active sep) allocatedT allocatedS
  obtain ⟨owned, cleanup, zero⟩ := OpenCall.preserve_store_premises kept before.owned before.cleanup before.zero
  exact ⟨overwrite_world sep values allocatedT allocatedS before.world, owned, cleanup, zero, before.size⟩

private theorem published {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    {v w : Sparse.Scalar} (sep : Separate m p)
    (before : Published m.scalarRel (m.owners.emptyPayload m.call) t s m.call m.loc) :
    Published m.scalarRel (m.owners.emptyPayload m.call)
      (overwrite t p.location v) (overwrite s p.location w) m.call m.loc :=
  ⟨before.token, by simpa [PublicAt, overwrite, protected_ne sep] using before.publicByte⟩

private theorem postExit {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (allocatedT : t.heap p.location = some oldT) (allocatedS : s.heap p.location = some oldS)
    (before : PostExit m t s) :
    PostExit m (overwrite t p.location v) (overwrite s p.location w) :=
  ⟨overwrite_rel before.related allocatedT allocatedS values,
    by simpa [PublicAt, overwrite, protected_ne sep] using before.publicByte,
    before.targetEnded, before.sourceEnded⟩

theorem transport_activation {program : OpenCall.Program} {m : Model} {p : Sparse.Place}
    {start finish : Sparse.State} {first last : Thread} {n : Nat} (value : Sparse.Scalar)
    (sep : Separate m p) (permit : Permit p start)
    (steps : Concurrent.LocalSteps (Activation.TraceStep program m.cell m.loc) n first start last finish) :
    Concurrent.LocalSteps (Activation.TraceStep program m.cell m.loc) n
      first (overwrite start p.location value) last (overwrite finish p.location value) ∧
      finish.heap p.location = start.heap p.location ∧ Permit p finish := by
  obtain ⟨run, heap, blocks, calls⟩ := Trace.run value sep.pointerBlock sep.protectedBlock steps
  obtain ⟨_, old⟩ := permit.allocated
  obtain ⟨_, tree, write⟩ := permit.fixedTree
  exact ⟨run, heap, ⟨permit.size, ⟨_, heap.trans old⟩,
    ⟨_, blocks.trans tree, by rwa [calls]⟩⟩⟩

theorem overwrite_cleanup {m : Model} {p : Sparse.Place} {t s : Slot} {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (allocatedT : t.2.heap p.location = some oldT) (allocatedS : s.2.heap p.location = some oldS)
    (phase : CleanupPhase m t s) :
    CleanupPhase m (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  cases phase with
  | cleanup before => exact .cleanup (overwrite_active sep values allocatedT allocatedS before)
  | published rel pub wf retag =>
    exact .published (overwrite_rel rel allocatedT allocatedS values) (published sep pub)
      (overwrite_wf wf allocatedS) ⟨retag.active, retag.footprint⟩
  | exit rel pub wf retag =>
    exact .exit (overwrite_rel rel allocatedT allocatedS values) (published sep pub)
      (overwrite_wf wf allocatedS) ⟨retag.active, retag.footprint⟩
  | ended before => exact .ended (postExit sep values allocatedT allocatedS before)
  | returned before => exact .returned (postExit sep values allocatedT allocatedS before)


theorem overwrite_phase {m : Model} {pending : Source.Expr → Source.Expr → Prop} {p : Sparse.Place} {t s : Slot} {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (allocatedT : t.2.heap p.location = some oldT) (allocatedS : s.2.heap p.location = some oldS)
    (phase : PhaseUsing m pending t s) :
    PhaseUsing m pending (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  cases phase with
  | reserved pending before site =>
    have kept := retains (v := v) (w := w) (protected_ne sep) sep.publicByte allocatedT allocatedS
    exact .reserved pending (overwrite_world sep values allocatedT allocatedS before) (preserve_site site kept)
  | activating shape target source before =>
    obtain ⟨runT, atT, _⟩ := Trace.run v sep.pointerBlock sep.protectedBlock target
    obtain ⟨runS, atS, _⟩ := Trace.run w sep.pointerBlock sep.protectedBlock source
    exact .activating shape runT runS (overwrite_active sep values (atT.trans allocatedT) (atS.trans allocatedS) before)
  | active pending before => exact .active pending (overwrite_active sep values allocatedT allocatedS before)
  | cleanup before => exact .cleanup (overwrite_active sep values allocatedT allocatedS before)
  | published rel pub wf retag =>
    exact .published (overwrite_rel rel allocatedT allocatedS values) (published sep pub)
      (overwrite_wf wf allocatedS) ⟨retag.active, retag.footprint⟩
  | exit rel pub wf retag =>
    exact .exit (overwrite_rel rel allocatedT allocatedS values) (published sep pub)
      (overwrite_wf wf allocatedS) ⟨retag.active, retag.footprint⟩
  | ended before => exact .ended (postExit sep values allocatedT allocatedS before)
  | returned before => exact .returned (postExit sep values allocatedT allocatedS before)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
