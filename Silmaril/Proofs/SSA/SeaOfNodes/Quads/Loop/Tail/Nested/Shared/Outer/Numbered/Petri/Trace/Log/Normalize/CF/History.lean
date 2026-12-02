module

public import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.CF.Defs
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Normalize.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Completeness.Phases
import Silmaril.Proofs.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Log.Replay
import Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Trace.Inversion.Thms
import Silmaril.SSA.RVSDG.NestedTheta.Petri.Cut.Inversion.Thms

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log.Normalize.CF.Proofs

open SeaOfNodes.Diamond (ValueSort)
open SeaOfNodes.Loop.MLIR.CF (Op model)
open Silmaril.MLIR.Arith (Width)
open Blocks (Bank)
open RVSDG.NestedTheta.Petri (finished pending finished_no_step)
open RVSDG.NestedTheta.Petri.Replay (markingDecEq)

variable {regs : List (ValueSort Width)} {out : ValueSort Width} {size : Nat}
variable {src : Source Op regs out size} {entry : Fin size} (p : Program src entry)
variable (input : Bank (regs := regs) model)

private abbrev projection : RootMark p → ThetaMark p := (entryCut p).rest semantics
local notation "view" => projection p
local notation "rootStart" => pending semantics (emitted p)
local notation "bodyStart" => pending semantics (thetaBody p)

private def rowsFrom (start : RootMark p) (roots : List (RootMark p)) : List (Observation regs size) :=
  letI := markingDecEq semantics colourEq (entryTail p)
  (readLatch p (view start)).toList ++ (changes view start roots).filterMap (readLatch p)

private theorem rows_cons (start after : RootMark p) (rest : List (RootMark p))
    (distinct : view start ≠ view after) :
    rowsFrom p start (after :: rest) = (readLatch p (view start)).toList ++ rowsFrom p after rest := by
  simp only [rowsFrom, changes, ite_eq_right distinct, List.filterMap_cons]
  cases readLatch p (view after) <;> rfl

private theorem rows_skip (start after : RootMark p) (rest : List (RootMark p))
    (unread : readLatch p (view start) = none) :
    rowsFrom p start (after :: rest) = rowsFrom p after rest := by
  by_cases same : view start = view after
  · simp only [rowsFrom, changes, same, ite_true]
  · rw [rows_cons p start after rest same, unread]
    rfl

private theorem waiting_read (pre : PreMark p) (old : Bank (regs := regs) model)
    (body : BodyMark p) :
    readLatch p (view (atBody p pre old body)) =
      (finished semantics (thetaBody p) old PUnit.unit body).bind fun packet =>
        (readOuter p old body).map fun outer =>
          ⟨old, p.outerEdgeOccurrence (MLIR.CF.Phi.arrivalSide (p := p) old), outer,
            feedback packet, nextBankOf packet⟩ := by
  have mark : view (atBody p pre old body) =
      (.waiting (0 : Fin 1) (old, body), PUnit.unit) :=
    (entryCut p).rest_attach semantics pre _
  rw [mark]
  rfl

private theorem pending_read (old : Bank (regs := regs) model) :
    finished semantics (thetaBody p) old PUnit.unit bodyStart = none := by
  have bind_pending {sigs : List (List (SeaOfNodes.Diamond.Ty Width))}
      (term : RVSDG.NestedTheta.Term (Join.Opcode Op) (SeaOfNodes.Diamond.dataPorts regs) [] sigs
        (Diamond.bodyPorts regs)) (nonempty : sigs ≠ []) :
      finished semantics term old PUnit.unit (pending semantics term) = none := by
    cases term with
    | ret => exact False.elim (nonempty rfl)
    | bind => rfl
  exact bind_pending (thetaBody p) (by unfold bodySigs; simp [Nested.Numbered.splitSigs])

private theorem after_unread (pre : PreMark p) (again : Bool) (next : Bank (regs := regs) model) :
    readLatch p (view (afterLatch p pre again next)) = none := by
  cases again
  · have mark : view (afterLatch p pre false next) = (.done next, PUnit.unit) :=
      (entryCut p).rest_attach semantics pre _
    rw [mark]
    rfl
  · change readLatch p (view (atBody p pre next bodyStart)) = none
    rw [waiting_read, pending_read]
    rfl

private theorem body_rows (pre : PreMark p) (old : Bank (regs := regs) model)
    (first : BodyMark p) (body : List (BodyMark p)) (rest : List (RootMark p))
    (legal : List.IsChain (BodyFire p old) (first :: body)) :
    rowsFrom p (atBody p pre old first) (body.map (atBody p pre old) ++ rest) =
      rowsFrom p (atBody p pre old (body.getLastD first)) rest := by
  induction body generalizing first with
  | nil => rfl
  | cons after tail ih =>
    obtain ⟨step, later⟩ := List.isChain_cons_cons.mp legal
    have unfinished : finished semantics (thetaBody p) old PUnit.unit first = none := by
      cases done : finished semantics (thetaBody p) old PUnit.unit first with
      | none => rfl
      | some packet => exact False.elim (finished_no_step _ _ _ _ done step)
    have unread : readLatch p (view (atBody p pre old first)) = none := by
      rw [waiting_read, unfinished]
      rfl
    rw [List.map_cons, List.cons_append, List.getLastD_cons, rows_skip p _ _ _ unread]
    exact ih after later

private theorem slice_rows {pre : PreMark p} {old outer : Bank (regs := regs) model}
    {roots : List (RootMark p)} (slice : Slice p input pre old bodyStart roots)
    (read : slice.firstOuter = some outer) :
    rowsFrom p (atBody p pre old bodyStart) roots =
      slice.observation p input outer :: rowsFrom p slice.after slice.remaining := by
  have ready := completed_activation p old (Log.Proofs.reaches _ _ slice.legal)
    (Option.isSome_iff_exists.mpr ⟨_, slice.complete⟩)
  have outerEq : outer = (packetsAt p old).outer.2 :=
    Option.some.inj (read.symm.trans (slice.firstOuter_eq p input))
  have observed : readLatch p (view (atBody p pre old (slice.body.getLastD bodyStart))) =
      some (slice.observation p input outer) := by
    rw [waiting_read, slice.complete, ready.1, outerEq]
    rfl
  have unread : readLatch p (view slice.after) = none := by
    rw [slice.destination]
    exact after_unread p _ _ _
  have distinct : view (atBody p pre old (slice.body.getLastD bodyStart)) ≠ view slice.after := by
    intro same
    rw [same, unread] at observed
    cases observed
  refine (congrArg (rowsFrom p (atBody p pre old bodyStart)) slice.split).trans ?_
  rw [body_rows p pre old _ _ _ slice.legal, rows_cons p _ _ _ distinct, observed]
  rfl

private theorem recovered_rows {pre : PreMark p} {old : Bank (regs := regs) model}
    {roots : List (RootMark p)} (found : Recovered p input pre old roots) :
    rowsFrom p (atBody p pre old bodyStart) roots = found.observations p input := by
  induction found with
  | stop slice outer read _ empty _ _ =>
    rw [slice_rows p input slice read, empty]
    have unread : readLatch p (view slice.after) = none := by
      rw [slice.destination]
      exact after_unread p _ _ _
    simp [rowsFrom, unread, changes, Recovered.observations]
  | again slice outer read again _ ih =>
    have restart : slice.after = atBody p pre (nextBankOf slice.packet) bodyStart := by
      rw [slice.destination, again]
      rfl
    rw [slice_rows p input slice read, restart, ih]
    rfl

private theorem pending_unread {mark : RootMark p} (isPending : thetaPending p mark = true) :
    readLatch p (view mark) = none := by
  have markEq : view mark = (.pending, PUnit.unit) := Completeness.Proofs.pending_cell p isPending
  rw [markEq]
  rfl

private theorem skip_prefix (first : RootMark p) (front : List (RootMark p))
    (remaining : List (RootMark p)) (isPending : thetaPending p first = true)
    (allPending : ∀ mark ∈ front, thetaPending p mark = true) :
    rowsFrom p first (front ++ remaining) = rowsFrom p first remaining := by
  induction front generalizing first with
  | nil => rfl
  | cons after rest ih =>
    have still := allPending after (by simp)
    rw [List.cons_append, rows_skip p _ _ _ (pending_unread p isPending),
      ih after still (fun mark mem => allPending mark (List.mem_cons_of_mem _ mem))]
    have same : view after = view first := (Completeness.Proofs.pending_cell p still).trans
      (Completeness.Proofs.pending_cell p isPending).symm
    cases remaining with
    | nil => simp [rowsFrom, changes, pending_unread p still, pending_unread p isPending]
    | cons next tail => unfold rowsFrom changes; rw [same]

private theorem entered_pending (start : RootMark p) (roots : List (RootMark p))
    (checked : Entered p input start roots) (success : enter? p input start roots = some checked) :
    ∀ mark ∈ checked.earlier, thetaPending p mark = true := by
  induction roots generalizing start with
  | nil => cases success
  | cons after rest ih =>
    cases fire : RVSDG.NestedTheta.Petri.Replay.checkFire semantics colourEq (emitted p)
        input PUnit.unit start after with
    | none => simp [enter?, fire] at success
    | some step =>
      simp only [enter?, fire, bind, Option.bind] at success
      split at success
      · cases success
      · rename_i phase
        cases parsed : enter? p input after rest with
        | none => simp [parsed] at success
        | some found =>
          simp only [parsed, Option.some.injEq] at success
          subst checked
          intro mark mem
          rcases List.mem_cons.mp mem with rfl | tail
          · simp [thetaPending, phase]
          · exact ih after found parsed mark tail
      · split at success
        · split at success
          · cases success
            simp
          · cases success
        · cases success

theorem scanned_rows {roots : List (RootMark p)} (checked : Complete p input roots)
    (success : scan p input roots = some checked) :
    originalObservations p roots = checked.observations p input := by
  have parsed : enter? p input rootStart roots = some checked.started := by
    cases entered : enter? p input rootStart roots with
    | none => simp [scan, entered] at success
    | some found =>
      cases recovered : recover? p input found.pre roots.length (entryBank (src := src) (entry := entry) input)
          found.remaining with
      | none => simp [scan, entered, recovered] at success
      | some remaining =>
        simp only [scan, entered, recovered, bind, Option.bind, Option.some.injEq, pure] at success
        subst checked
        rfl
  have unread := pending_unread p (Completeness.Proofs.start_pending p)
  have initial : rowsFrom p rootStart roots = originalObservations p roots := by
    simp only [rowsFrom, unread, Option.toList, List.nil_append, originalObservations, thetaChanges]
  rw [← initial]
  refine (congrArg (rowsFrom p rootStart) checked.started.split).trans ?_
  rw [
    skip_prefix p _ _ _ (Completeness.Proofs.start_pending p) (entered_pending p input _ _ _ parsed),
    rows_skip p _ _ _ unread]
  exact recovered_rows p input checked.recovery

end Silmaril.SSA.SeaOfNodes.Quads.Loop.Tail.Nested.Shared.Outer.Numbered.Petri.Log.Normalize.CF.Proofs
