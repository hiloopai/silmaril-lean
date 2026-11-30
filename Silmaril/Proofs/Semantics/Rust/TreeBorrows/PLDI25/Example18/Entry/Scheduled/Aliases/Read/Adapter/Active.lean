module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Ranked
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Adapter.Tail
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Read
open PhaseScheduler (Model Slot Active ActivationExpr runtimePool entryT entryS RelatedPrograms)
open PhaseScheduler.Aliases (atStore afterStore)
open Concurrent (PoolSafe PoolSteps)

theorem active_reader_ranked {m : Model} {programT programS : OpenCall.Program} {p : Sparse.Place}
    {t s : Sparse.State} (active : Active m t s)
    (site : PublicRead m.activeView m.owners m.loc t s p)
    (installedT : programT "g" = some (Callee.Read.fn p))
    (installedS : programS "g" = some (Callee.Read.fn p)) :
    ∃ vt vs, t.heap p.location = some vt ∧ s.heap p.location = some vs ∧ m.scalarRel vt vs ∧
      ∀ n, n < 4 →
        Prefix programT 1 (.inl (namedReaderExpr "g" p m.argGT m.restGT vt (n + 1)), t)
          (.inl (namedReaderExpr "g" p m.argGT m.restGT vt n), t) ∧
        Prefix programS 1 (.inl (namedReaderExpr "g" p m.argGS m.restGS vs (n + 1)), s)
          (.inl (namedReaderExpr "g" p m.argGS m.restGS vs n), s) :=
  named_reader_ranked installedT installedS rfl rfl active.world.framed.related site.store

private theorem certified {program : OpenCall.Program} {s s' : Sparse.State}
    {e : Source.Expr} {next : Thread}
    (planned : Activation.Step program s e next s')
    (unique : ∀ {out u}, Activation.Step program s e out u → out = next ∧ u = s') :
    Prefix program 1 (.inl e, s) (next, s') :=
  .advance (of_activation planned) (fun actual =>
    let ⟨expr, state⟩ := unique (activation_of_step ⟨_, _, planned⟩ actual)
    Prod.ext expr state) .done

theorem activation_handoff {m : Model} {programT programS : OpenCall.Program}
    {t s : Sparse.State} (held : PhaseScheduler.Aliases.Reserved m t s)
    (otherBlocks : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1)
    (safe : PoolSafe (Step programS) (runtimePool (.inl m.restFS, s))) :
    let t' := Activation.activatedCousinState t m.loc m.root m.via 0
    let s' := Activation.activatedCousinState s m.loc m.root m.via 10
    Prefix programT 4 (.inl m.restFT, t) (.inl m.atGT, t') ∧
    PoolSteps (Step programS) (runtimePool (.inl m.restFS, s)) (List.replicate 4 0)
      (runtimePool (.inl m.atGS, s')) ∧ Active m t' s' := by
  obtain ⟨copyT, copyS, derefT, derefS⟩ :=
    Activation.cousin_load_steps (programT := programT) (programS := programS) m.atGT m.atGS
      held.world.framed held.size held.cleanup
  have exposeStore : PoolSteps (Step programS) (runtimePool (.inl m.restFS, s)) [0, 0]
      (runtimePool (.inl (atStore m false), s)) :=
    .cons (.run rfl (of_activation copyS)) (.cons (.run rfl (of_activation derefS)) .refl)
  obtain ⟨next, after, actual⟩ := safe exposeStore (i := 0) rfl
  have storeSyntax : Tail m.argGS (atStore m false) :=
    ⟨rfl, ⟨trivial, trivial⟩, rfl, ⟨rfl, rfl⟩,
      ⟨rfl, ⟨trivial, trivial⟩, rfl, trivial, rfl, trivial, trivial⟩⟩
  have storeS := continuation_covered storeSyntax actual
  obtain ⟨rfl, rfl, storeT, frame, _, owned, cleanup, zero⟩ :=
    Activation.cousin_store_of_step (programT := programT) m.atGT m.atGS
      held.world.framed held.targetWF held.cleanup held.targetTree held.sourceTree storeS
  have a := certified copyT fun arbitrary =>
    (PhaseScheduler.Steps.activation_step (ActivationExpr.copy (cell := m.cell) (rest := m.atGT))
      rfl arbitrary copyT).2
  have b := certified derefT fun arbitrary =>
    (PhaseScheduler.Steps.activation_step
      (ActivationExpr.deref (cell := m.cell) (rest := m.atGT) [.pointer m.loc m.via])
      rfl arbitrary derefT).2
  have c := certified storeT fun arbitrary => Activation.literal_store_deterministic arbitrary storeT
  have d : Prefix programT 1
      (.inl (afterStore m true), Activation.activatedCousinState t m.loc m.root m.via 0)
      (.inl m.atGT, Activation.activatedCousinState t m.loc m.root m.via 0) :=
    certified (PhaseScheduler.Steps.let_step _ _) PhaseScheduler.Steps.let_step_inv
  exact ⟨prefix_append a (prefix_append b (prefix_append c d)),
    Adequacy.append_steps exposeStore (.cons (.run rfl (of_activation storeS))
      (.cons (.run rfl (of_activation (PhaseScheduler.Steps.let_step _ _))) .refl)),
    ⟨⟨frame, fun p allowed => preserve_public_store (m := m) (held.world.writes p allowed) (otherBlocks p allowed)⟩,
      owned, cleanup, zero, held.size⟩⟩

private theorem cleanup_observations {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    {firstT firstS : Slot} {n : Nat} {scheduleS : List Nat}
    (active : Active m t s) (zero : m.scalarRel (.integer 0) (.integer 0))
    (target : Prefix (installReadF m.targetProgram p) n firstT (.inl m.restGT, t))
    (source : PoolSteps (Step (installReadF m.sourceProgram p)) (runtimePool firstS) scheduleS
      (runtimePool (.inl m.restGS, s)))
    (safe : PoolSafe (Step (installReadF m.sourceProgram p)) (runtimePool firstS)) :
    Observations m p firstT firstS := by
  -- After g the local syntax never dispatches, so the cleanup scheduler can use empty tables.
  let post := { m with
    targetProgram := fun _ => none
    sourceProgram := fun _ => none
    allowed := fun _ => False
    resultRel := Eq
    argFT := .val []
    argFS := .val []
    argGT := .val []
    argGS := .val [] }
  have programs : RelatedPrograms post := {
    tables := by intro _ _ lookup; cases lookup
    argsF := rfl
    argsG := rfl
    otherBlock := fun _ h => h.elim
    zero := zero }
  have phase : PhaseScheduler.Aliases.Phase post (.inl m.restGT, t) (.inl m.restGS, s) :=
    .later (.cleanup ⟨⟨active.world.framed, fun _ h => h.elim⟩, active.owned, active.cleanup,
      active.zero, active.size⟩)
  have tailS : Continuation none m.restGS := afterG_local _ _ _
  have tailT : Continuation none m.restGT := afterG_local _ _ _
  have safePost : PoolSafe (Activation.Step post.sourceProgram) (runtimePool (.inl m.restGS, s)) :=
    (local_safe_iff (program := installReadF m.sourceProgram p) tailS).mp
      (by intro _ _ run _ _ lookup; exact safe (Adequacy.append_steps source run) lookup)
  obtain ⟨_, returns, targetSafe⟩ := PhaseScheduler.Aliases.scheduler_adequacy programs phase safePost
  refine ⟨prefix_safe target ((local_safe_iff tailT).mpr targetSafe), ?_⟩
  intro schedule last v run returned
  obtain ⟨_, _, after⟩ := Adequacy.prefix_return target run returned
  obtain ⟨_, sourceLast, sourceRun, sourceReturned, obs⟩ :=
    returns ((local_runs_iff tailT).mp after) returned
  exact ⟨_, sourceLast, Adequacy.append_steps source ((local_runs_iff tailS).mpr sourceRun),
    sourceReturned, obs.1, obs.2.1, ⟨obs.2.2.related, obs.2.2.publicByte,
      obs.2.2.targetEnded, obs.2.2.sourceEnded⟩⟩

theorem prepare_two_reader_entry {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag} {pF pG : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) :
    ∃ block atFT atFS,
      let m := model (installReadG programT pG) (installReadG programS pG) (fun _ => False)
        scalarRel Eq view owners s loc old block argFT argFS argGT argGS
      Prefix (installReaders programT pF pG) 16 (initial t loc old argFT argGT true) (.inl m.restFT, atFT) ∧
      Prefix (installReaders programS pF pG) 16 (initial s loc old argFS argGS false) (.inl m.restFS, atFS) ∧
      RetagReplay t atFT loc old m.via m.call ∧ RetagReplay s atFS loc old m.via m.call ∧
      PhaseScheduler.Aliases.Reserved m atFT atFS ∧
      (∀ p, PublicRead view owners loc t s p → Callee.PublicStore m.view m.owners loc atFT atFS p) := by
  let pt := installReaders programT pF pG
  let ps := installReaders programS pF pG
  obtain ⟨block, atFT, atFS, runT, runS, framed, wfEntryT, cleanup, _, _, replayT, replayS,
    shapeT, shapeS, fresh, outsideT, outsideS⟩ :=
    Allocation.init_allocate_retag_with_aliases (programT := pt) (programS := ps)
      related wfT wfS rootT rootS publicByte bounds argFT argFS argGT argGS
  let m := model (installReadG programT pG) (installReadG programS pG) (fun _ => False)
    scalarRel Eq view owners s loc old block argFT argFS argGT argGS
  have held : PhaseScheduler.Aliases.Reserved m atFT atFS :=
    ⟨⟨framed, fun _ h => h.elim⟩, wfEntryT, rfl, cleanup, shapeT, shapeS⟩
  have preserve (p : Sparse.Place) (site : PublicRead view owners loc t s p) :
      Callee.PublicStore m.view m.owners loc atFT atFS p :=
    public_store_after_entry wfT wfS fresh outsideT outsideS site.separate site.store
  have hand : Handoff m pF atFT atFS := ⟨held, preserve pF readerF⟩
  obtain ⟨_, _, _, _, _, firstReader⟩ := reader_ranked hand
  have readFT : Prefix pt 4 (entryT m atFT) (.inl m.restFT, atFT) :=
    reader_run (fun n rank => (firstReader n rank).1)
  have readFS : Prefix ps 4 (entryS m atFS) (.inl m.restFS, atFS) :=
    reader_run (fun n rank => (firstReader n rank).2)
  have beforeActivationT : Prefix pt 16 (initial t loc old argFT argGT true) (.inl m.restFT, atFT) :=
    prefix_append (of_steps runT rfl) readFT
  have beforeActivationS : Prefix ps 16 (initial s loc old argFS argGS false) (.inl m.restFS, atFS) :=
    prefix_append (of_steps runS rfl) readFS
  exact ⟨block, atFT, atFS, beforeActivationT, beforeActivationS, replayT, replayS, held, preserve⟩

theorem init_call_two_readers {programT programS : OpenCall.Program}
    {scalarRel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap}
    {t s : Sparse.State} {loc : Location} {old : Sparse.NumericTag} {pF pG : Sparse.Place}
    {argFT argFS argGT argGS : Source.Result}
    (related : StateRel scalarRel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt scalarRel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (readerF : PublicRead view owners loc t s pF) (readerG : PublicRead view owners loc t s pG)
    (zeroRel : scalarRel (.integer 0) (.integer 0))
    (safe : PoolSafe (Step (installReaders programS pF pG))
      (runtimePool (initial s loc old argFS argGS false))) :
    ∃ block atFT atFS,
      let m := model (installReadG programT pG) (installReadG programS pG) (fun _ => False)
        scalarRel Eq view owners s loc old block argFT argFS argGT argGS
      let activeT := Activation.activatedCousinState atFT loc old m.via 0
      let activeS := Activation.activatedCousinState atFS loc old m.via 10
      let target := initial t loc old argFT argGT true
      let source := initial s loc old argFS argGS false
      Prefix (installReaders programT pF pG) 24 target (.inl m.restGT, activeT) ∧
      PoolSteps (Step (installReaders programS pF pG)) (runtimePool source) (List.replicate 24 0)
        (runtimePool (.inl m.restGS, activeS)) ∧
      RetagReplay t atFT loc old m.via m.call ∧ RetagReplay s atFS loc old m.via m.call ∧
      Active m activeT activeS ∧ Observations m pF target source := by
  let pt := installReaders programT pF pG
  let ps := installReaders programS pF pG
  obtain ⟨block, atFT, atFS, beforeActivationT, beforeActivationS, replayT, replayS, held, keepRead⟩ :=
    prepare_two_reader_entry (programT := programT) (programS := programS) (pG := pG)
      (argFT := argFT) (argFS := argFS) (argGT := argGT) (argGS := argGS)
      related wfT wfS rootT rootS publicByte bounds readerF
  let m := model (installReadG programT pG) (installReadG programS pG) (fun _ => False)
    scalarRel Eq view owners s loc old block argFT argFS argGT argGS
  have reached := Adequacy.prefix_run beforeActivationS
  have safeAfterF : PoolSafe (Step ps) (runtimePool (.inl m.restFS, atFS)) := by
    intro _ _ run _ _ lookup
    exact safe (Adequacy.append_steps reached run) lookup
  obtain ⟨activationT, activationS, active⟩ :=
    activation_handoff (m := m) (programT := pt) held (fun _ h => h.elim) safeAfterF
  let activeT := Activation.activatedCousinState atFT loc old m.via 0
  let activeS := Activation.activatedCousinState atFS loc old m.via 10
  have activeLoad : PublicRead m.activeView m.owners m.loc activeT activeS pG :=
    ⟨preserve_public_store (m := m) (keepRead pG readerG) readerG.separate, readerG.separate⟩
  obtain ⟨_, _, _, _, _, secondReader⟩ := active_reader_ranked active activeLoad
    (programT := pt) (programS := ps) (by simp [pt, installReaders, installReadF, installReadG])
    (by simp [ps, installReaders, installReadF, installReadG])
  have readGT : Prefix pt 4 (.inl m.atGT, activeT) (.inl m.restGT, activeT) :=
    reader_run (fun n rank => (secondReader n rank).1)
  have readGS : Prefix ps 4 (.inl m.atGS, activeS) (.inl m.restGS, activeS) :=
    reader_run (fun n rank => (secondReader n rank).2)
  have target := prefix_append beforeActivationT (prefix_append activationT readGT)
  have source := Adequacy.append_steps reached (Adequacy.append_steps activationS (Adequacy.prefix_run readGS))
  exact ⟨block, atFT, atFS, target, source, replayT, replayS, active,
    cleanup_observations active zeroRel target source safe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read
