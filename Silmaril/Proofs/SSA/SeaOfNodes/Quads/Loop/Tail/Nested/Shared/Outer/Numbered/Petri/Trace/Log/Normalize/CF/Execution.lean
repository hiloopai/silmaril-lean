module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.CF.Defs
import Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.CF.History
import Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.CF.Latch
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.Thms
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.MLIR.CF.Comparison.Thms
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Numbered.Execution.Thms
import Silmaril.SSA.RVSDG.NestedTheta.Petri.Thms
import Silmaril.SSA.RVSDG.NestedTheta.Thms

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log.Normalize.CF.Proofs

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op model evalOp)
open Silmaril.MLIR.Arith (Width)
open SeaOfNodes.MLIR.Lowering (encodeValues)
open Blocks (Bank)
open RVSDG.NestedTheta (Graph Term iterate)
open RVSDG.NestedTheta.Petri (finished finishes_iff pending)

variable {regs : List (ValueSort Width)} {out : ValueSort Width} {size : Nat}
variable {src : Source Op regs out size} {entry : Fin size} (p : Program src entry)
variable (input : Bank (regs := regs) model)

private theorem iterate_count {pre : PreMark p} {old : Bank (regs := regs) model}
    {roots : List (RootMark p)} (recovered : Recovered p input pre old roots) (fuel : Nat) :
    ∃ final, iterate ((thetaBody p).run semantics fuel) (fun tag => tag.down.val == 1)
      (recovered.observations p input).length old = some final := by
  have step (old : Bank (regs := regs) model) : (thetaBody p).run semantics fuel old =
      some (RVSDG.Theta.bodyResult semantics ((nextBank p model old).get p.again).down
        (nextBank p model old)) := by
    rw [← Term.toTerm_toGraph (thetaBody p), Graph.run_toTerm]
    exact activation_run p model fuel old
  induction recovered with
  | @stop old roots slice outer read halt empty result done =>
    have packet := slice.packet_eq p input
    have stop : feedback (RVSDG.Theta.bodyResult semantics ((nextBank p model old).get p.again).down
        (nextBank p model old)) = false :=
      (congrArg feedback packet).symm.trans halt
    refine ⟨nextBank p model old, ?_⟩
    simp only [Recovered.observations, List.length_cons, List.length_nil, iterate, step]
    cases guard : ((nextBank p model old).get p.again).down
    · rfl
    · rw [guard] at stop
      cases stop
  | @again old roots slice outer read again later ih =>
    have packet := slice.packet_eq p input
    have restart : feedback (RVSDG.Theta.bodyResult semantics ((nextBank p model old).get p.again).down
        (nextBank p model old)) = true :=
      (congrArg feedback packet).symm.trans again
    have bank : nextBankOf slice.packet = nextBank p model old := by
      rw [packet]
      cases ((nextBank p model old).get p.again).down <;> rfl
    obtain ⟨final, ran⟩ := ih
    refine ⟨final, ?_⟩
    simp only [Recovered.observations, List.length_cons, iterate, step]
    cases guard : ((nextBank p model old).get p.again).down
    · rw [guard] at restart
      cases restart
    · exact bank ▸ ran

private theorem complete_run {roots : List (RootMark p)} (checked : Complete p input roots) :
    (lower p).run semantics (checked.observations p input).length input = some (checked.result p input) := by
  let fuel := (checked.observations p input).length
  obtain ⟨final, iterations⟩ := iterate_count p input checked.recovery fuel
  have ran : (lower p).run semantics fuel input = some (.cons (final.get p.result) .nil) := by
    change (Shared.Numbered.Execution.lower p.toControl (thetaBody p)).run semantics fuel input = _
    refine (Shared.Numbered.Execution.lower_iterate p.toControl model (thetaBody p) fuel input).trans ?_
    exact congrArg (Option.map fun bank => RVSDG.Tuple.cons (bank.get p.result) .nil) iterations
  obtain ⟨other, returned⟩ := (finishes_iff semantics (lower p) input _).mp (checked.finishes p input)
  obtain ⟨a, first⟩ := (lower p).returns_eventually semantics input _ ⟨fuel, ran⟩
  obtain ⟨b, second⟩ := (lower p).returns_eventually semantics input _ ⟨other, returned⟩
  have same := (first (max a b) (Nat.le_max_left _ _)).symm.trans (second _ (Nat.le_max_right _ _))
  exact ran.trans same

theorem normalized_rows {roots : List (RootMark p)} {checked : Complete p input (normalize p roots)}
    (success : scanNormalized p input roots = some checked) :
    originalObservations p roots = checked.observations p input := by
  have accepted : scan p input (normalize p roots) = some checked := by
    simp only [scanNormalized] at success
    split at success
    · exact success
    · cases success
  exact (congrArg (List.filterMap (readLatch p)) (normalize_theta p roots)).symm.trans
    (scanned_rows p input checked accepted)

theorem run_cf {roots : List (RootMark p)} {checked : Complete p input (normalize p roots)}
    (success : scanNormalized p input roots = some checked) :
    (MLIR.CF.lower p).run evalOp (sourceVisits p model (originalObservations p roots).length input + 1)
      (encodeValues input) = some (encodeValues (ins := [out]) (checked.result p input)) := by
  rw [normalized_rows p input success, MLIR.CF.Comparison.cf_at_activations, complete_run p input checked]
  rfl

private theorem recovered_order {pre : PreMark p} {old : Bank (regs := regs) model}
    {roots : List (RootMark p)} (checked : Recovered p input pre old roots) :
    ((checked.observations p input).head?.map Observation.old = some old) ∧
      List.IsChain (fun previous next => previous.restarts = true ∧ previous.next = next.old)
        (checked.observations p input) := by
  induction checked with
  | stop slice outer read halt empty result done =>
    exact ⟨rfl, .singleton _⟩
  | again slice outer read feedback recovery ih =>
    simp only [Recovered.observations]
    generalize rowsEq : recovery.observations p input = rows at ih ⊢
    cases rows with
    | nil => cases ih.1
    | cons first rest =>
      exact ⟨rfl, .cons_cons (a := slice.observation p input outer) ⟨feedback, (Option.some.inj ih.1).symm⟩ ih.2⟩

theorem original_order (roots : List (RootMark p)) (legal : FireComplete p input roots) :
    ((originalObservations p roots).head?.map Observation.old =
      some (entryBank (src := src) (entry := entry) input)) ∧
      List.IsChain (fun previous next => previous.restarts = true ∧ previous.next = next.old)
        (originalObservations p roots) := by
  obtain ⟨checked, success⟩ := Option.isSome_iff_exists.mp
    ((scanNormalized_isSome_iff p input roots).mpr legal)
  rw [normalized_rows p input success]
  exact recovered_order p input checked.recovery

theorem original_cf (roots : List (RootMark p)) (legal : FireComplete p input roots)
    (inner : Shared.MLIR.CF.InnerPhi.Rows p.toRoutes) (outer : MLIR.CF.Phi.Rows p) :
    ∃ result, finished semantics (emitted p) input PUnit.unit
        (roots.getLastD (pending semantics (emitted p))) = some result ∧
      (MLIR.CF.lower p).run evalOp (sourceVisits p model (originalObservations p roots).length input + 1)
        (encodeValues input) = some (encodeValues (ins := [out]) result) ∧
      ∀ seen ∈ originalObservations p roots,
        seen.Agrees p input inner outer ∧ cfLatchOccurrence p input seen.old = some (latchOccurrence p seen) := by
  obtain ⟨checked, success⟩ := Option.isSome_iff_exists.mp
    ((scanNormalized_isSome_iff p input roots).mpr legal)
  refine ⟨checked.result p input, normalized_returned p input roots checked, run_cf p input success, ?_⟩
  rw [normalized_rows p input success]
  intro seen mem
  have agrees := checked.observations_agree p input inner outer seen mem
  exact ⟨agrees, latch_occurrence p input seen agrees.2.2.2⟩

theorem same_observations {left right : List (RootMark p)} (first : FireComplete p input left)
    (second : FireComplete p input right) :
    originalObservations p left = originalObservations p right := by
  obtain ⟨a, scannedA⟩ := Option.isSome_iff_exists.mp
    ((scanNormalized_isSome_iff p input left).mpr first)
  obtain ⟨b, scannedB⟩ := Option.isSome_iff_exists.mp
    ((scanNormalized_isSome_iff p input right).mpr second)
  rw [normalized_rows p input scannedA, normalized_rows p input scannedB]
  exact a.observations_eq p input b

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log.Normalize.CF.Proofs
