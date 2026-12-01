module

import Silmaril.Semantics.ITreeInterpret.Thms
import Silmaril.Logic.ITree.Institution.Trace.Thms
import Silmaril.SSA.Isotope.Bridge.RetainedBitRTL.Flat.Monadic.Fold.Thms

/-! Literal two-opcode graphs with a nonzero start and three Bit exits. -/

namespace Silmaril.Isotope.Bridge.RetainedBitRTL.Regression

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement (sourceIncluded)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check.Refinement.Ordered.Source (tagged)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles (Table)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.Check (Witness)
open Silmaril.Elgot.ITree (HasTrace hasTrace_vis_request)
open Silmaril.Elgot.ITree.Interpret (fold)
open Silmaril.Logic.ITree
open Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (bit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll (Result encodeBit)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.BitTable.RetainedBit.FiniteTrees.Silent.Cycles.Pending.WeakTree.Source (small_tree)

attribute [local instance] small_tree

/-- Left replies cycle through both rows and write the payload into the
only register. Right replies take one of the ordered exits. -/
private def cycle (exit : Fin 3) : Graph 1 3 :=
  ⟨(Row.jump (.inl 1)).body,
   [(.inl 0, ⟨(), (Row.ask true (.inl 1) (.inr exit)).body⟩),
    (.inl 1, ⟨(), (Row.ask false (.inl 0) (.inr 0)).body⟩)]⟩

private def forwarded : Graph 2 3 :=
  ⟨(Row.jump (.inl 2)).body,
   [(.inl 0, ⟨(), (Row.ask true (.inl 1) (.inr 1)).body⟩),
    (.inl 1, ⟨(), (Row.ask false (.inl 0) (.inr 0)).body⟩),
    (.inl 2, ⟨(), (Row.jump (.inl 1)).body⟩)]⟩

private def admitted (exit : Fin 3) : TableRTL 1 3 := (admit? (cycle exit)).getD
  ⟨0, fun _ => .jump (.inr 0)⟩

example : (admit? (cycle 1)).isSome = true := by decide

example : compare? (cycle 1) forwarded = some true := by decide

example : compare? (cycle 1) (cycle 2) = some false := by decide

private theorem admitted_one : admit? (cycle 1) = some (admitted 1) := by
  -- The test below forces the executable validator; the result includes a
  -- function of positions, so we compare only the Option tag by computation.
  cases h : admit? (cycle 1) with
  | none => have found : (admit? (cycle 1)).isSome = true := by decide
            simp [h] at found
  | some t => simp [admitted, h]

private theorem admitted_two : admit? (cycle 2) = some (admitted 2) := by
  cases h : admit? (cycle 2) with
  | none => have found : (admit? (cycle 2)).isSome = true := by decide
            simp [h] at found
  | some t => simp [admitted, h]

private def found : Option (Witness 3) := (admitted 1).counterexample (admitted 2)

example : (found.map fun w => (w.word.toList.length, w.observation)) = some (4, .returned 1 false) := by
  decide

example : ∃ w : Witness 3, found = some w ∧
    HasTrace (run (cycle 1) w.input) (trace w.word w.observation.outcome) ∧
    ¬ HasTrace (run (cycle 2) w.input) (trace w.word w.observation.outcome) := by
  cases h : found with
  | none => have present : found.isSome = true := by decide
            simp [h] at present
  | some w => exact ⟨w, rfl, counterexample_trace admitted_one admitted_two h⟩

private def compiled : Outline.Compiled 3 :=
  Outline.compile (admitted 1).lower (admitted 1).lower.start

-- Inspect the physical request reached after the false-tag reply writes true.
private def seed : Fin compiled.count := ⟨1, by decide⟩
private def next : Fin compiled.count := ⟨2, by decide⟩

private theorem pending_after_write : HasTrace (run (cycle 1) false)
    (.exchange (.ask (false,false)) (false,true) (.request (.ask (true,true)))) := by
  rw [run_eq_lower admitted_one, Source.runAt_eq_compiled, runRegion_eq_run]
  change HasTrace (WeakTree.run compiled.table (compiled.select false)) _
  have start : compiled.select false = .jump seed.succ := rfl
  rw [start, run_request]
  have query : (compiled.table.opcode seed, compiled.table.query seed) = (false, false) := by decide
  rw [query, Silmaril.Elgot.ITree.hasTrace_vis_exchange_iff]
  have jump : compiled.table.reply seed false true = .jump next.succ := rfl
  rw [jump, run_request]
  have changed : (compiled.table.opcode next, compiled.table.query next) = (true, true) := by decide
  rw [changed]
  exact hasTrace_vis_request _ _

-- Written on the SSA side with direct exits and a separate silent row.
-- All three outward positions are reachable when finishing is enabled.
private def source (finishAt : Option (Fin 3)) : Table 3 3 :=
  ⟨1, fun i =>
    if i = 0 then .ask true (fun history => history 0)
      (.stop fun history => .jump 1 (history 0))
      (.stop fun history => match finishAt with
        | none => .jump 3 (history 0)
        | some e => .exit e (history 0))
    else if i = 1 then .ask false (fun history => history 0)
      (.stop fun history => .jump 0 (history 0))
      (.stop fun history => .jump 2 (history 0))
    else if i = 2 then .ask false (fun history => history 0)
      (.stop fun history => .exit 0 (history 0))
      (.stop fun history => .exit 2 (history 0))
    else .stop fun history => .jump 3 (history 0)⟩

private def productive : TableRTL 3 3 :=
  (raise? (source (some 1))).get (by decide)

private def silent : TableRTL 3 3 :=
  (raise? (source none)).get (by decide)

private theorem raises_productive : raise? (source (some 1)) = some productive :=
  (Option.some_get _).symm

private theorem raises_silent : raise? (source none) = some silent :=
  (Option.some_get _).symm

example : (raiseGraph? (source (some 1))).map (fun g => Row.read g.entry) =
    some (some (.jump (.inl 1))) := by decide

example : productive.row 0 = .ask true (.inl 1) (.inr 1) ∧
    productive.row 1 = .ask false (.inl 0) (.inl 2) ∧
    productive.row 2 = .ask false (.inr 0) (.inr 2) := by decide

example (b : Bool) : Source.runAt productive.lower productive.lower.start b =
    Source.runAt (source (some 1)) (source (some 1)).start b :=
  lower_raised_run raises_productive b

-- Turning one diverging continuation into a return is a strict increase.
example : sourceIncluded (source none) (source (some 1)) = true ∧
    sourceIncluded (source (some 1)) (source none) = false := by decide

example : compare? silent.written productive.written = some true ∧
    compare? productive.written silent.written = some false := by
  rw [compare_raised raises_silent raises_productive, compare_raised raises_productive raises_silent]
  decide

-- Reading the incoming Bit after an ask requires a different RTL grammar.
private def usesOlder : Table 3 3 :=
  { source (some 1) with
    program := fun _ =>
      .ask false (fun history => history 0)
        (.stop fun history => .exit 0 (history 1))
        (.stop fun history => .exit 1 (history 0)) }

example : (raise? usesOlder).isNone := by decide

private def reraised : TableRTL (1+3) 3 :=
  (raise? (admitted 1).lower).get (by decide)

private theorem reraises : raise? (admitted 1).lower = some reraised :=
  (Option.some_get _).symm

example : reraised.start.val = 1 := by decide

example (b : Bool) : run (cycle 1) b = run reraised.written b :=
  raise_lowered_run admitted_one reraises b

-- Transport a pending query after the cycle edge assigns a new Bit.
example : HasTrace (run reraised.written false)
    (.exchange (.ask (false,false)) (false,true) (.request (.ask (true,true)))) := by
  rw [← raise_lowered_run admitted_one reraises false]
  exact pending_after_write

private def flat (exit : Fin 3) : Flat.Code 1 3 :=
  Flat.encode (admitted exit)

example : (Flat.ofNamed? (cycle 1)).isSome := by decide

example : (flat 1).entry = .br (1 : Fin 5) (.bv 0) := rfl

example : (Flat.ofSource? (source (some 1))).map
    (fun g => match g.entry with | .br j _ => some j.val | _ => none) = some (some 1) := by decide

example : (Flat.ofSource? usesOlder).isNone := by decide

private def flatForwarded : Flat.Code 2 3 :=
  (Flat.ofNamed? forwarded).get (by decide)

example : Flat.compare? (flat 1) flatForwarded = some true ∧
    Flat.compare? (flat 1) (flat 2) = some false := by decide

private theorem flat_one : Flat.admit? (flat 1) = some (admitted 1) :=
  Flat.admit_iff.mpr rfl

-- A jump taken on a true Bit must keep the true payload.
private def wrongPayload : Flat.Code 1 3 :=
  { flat 1 with
    block := fun _ => .case (.bv 0) (.br 0 (.inl .unit)) (.br 0 (.inl .unit)) }

example : (Flat.admit? wrongPayload).isNone := by decide

example : HasTrace (Flat.run (flat 1) false)
    (.exchange (.ask (false,false)) (false,true) (.request (.ask (true,true)))) := by
  rw [Flat.run_eq_named flat_one, RetainedBitRTL.admit_sound admitted_one]
  exact pending_after_write

private def flatWitness := Flat.counterexample? (flat 1) (flat 2)

example : (flatWitness.map fun w => (w.word.toList.length, w.observation)) =
    some (4, .returned 1 false) := by decide

example : ∃ w : Witness 3, flatWitness = some w ∧
    HasTrace (Flat.run (flat 1) w.input) (trace w.word w.observation.outcome) ∧
    ¬ HasTrace (Flat.run (flat 2) w.input) (trace w.word w.observation.outcome) := by
  cases h : flatWitness with
  | none => have present : flatWitness.isSome = true := by decide
            simp [h] at present
  | some w => exact ⟨w, rfl, Flat.counterexample_trace h⟩

-- The last row's backward target is present in the full table and absent
-- from its empty suffix, so the forward interpreter's hypothesis fails.
example : ¬ Silmaril.SSA.LambdaRTL.CFG.Cyclic.IsForward (cycle 1) := by
  intro forward
  have hit := forward.2.1 (.inl 0) (by decide)
  contradiction

private def swapOpcodes : Equiv.Perm Bool :=
  ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private def comparison : Flat.Sentence := ⟨3, 1, 1, flat 1, flat 2⟩

private def renamed : Flat.Sentence := comparison.map swapOpcodes

private theorem renamedAdmitted : renamed.Admitted := by
  unfold Flat.Sentence.Admitted
  decide

example : (Flat.read renamed.left renamedAdmitted.1).start.val = 1 ∧
    (Flat.read renamed.left renamedAdmitted.1).row (1 : Fin 2) =
      .ask true (.inl (0 : Fin 2)) (.inr (0 : Fin 3)) := by decide

example : renamed.check = some false := by decide

private def renamedWitness := Flat.counterexample? renamed.left renamed.right

example : (renamedWitness.map fun w =>
    (w.input, w.word.toList.map (fun e => (e.label, e.query, e.right, e.payload)), w.observation)) =
    some (false, [(true, false, false, false), (false, false, false, true),
      (true, true, false, true), (false, true, true, false)], .returned (1 : Fin 3) false) := rfl

private theorem renamedCounterexample : ∃ w : Witness 3, renamedWitness = some w ∧
    HasTrace (Flat.run renamed.left w.input) (trace w.word w.observation.outcome) ∧
    ¬ HasTrace (Flat.run renamed.right w.input) (trace w.word w.observation.outcome) := by
  cases h : renamedWitness with
  | none => have present : renamedWitness.isSome = true := by decide
            simp [h] at present
  | some w => exact ⟨w, rfl, Flat.counterexample_trace h⟩

example : ¬ renamed.Satisfies (TraceInstitution.allRepliesModel Source.Handled.signature) := by
  obtain ⟨w, _, returned, missing⟩ := renamedCounterexample
  intro sat
  have atInput := (renamed.satisfaction renamedAdmitted _).mp sat w.input
  have included := (TraceInstitution.sat_allReplies_hasTrace_iff _ _).mp atInput
  exact missing (included _ returned)

example : ∃ w : Witness 3, renamedWitness = some w ∧
    (w.observation.outcome, w.word) ∈ (tagged.evaluate renamed.left.erase w.input).outcomes ∧
      (w.observation.outcome, w.word) ∉ (tagged.evaluate renamed.right.erase w.input).outcomes := by
  obtain ⟨w, found, _, _⟩ := renamedCounterexample
  exact ⟨w, found, Flat.Monadic.counterexample_tagged renamed renamedAdmitted found⟩

private def spin : TableRTL 1 3 := ⟨1, fun _ => .jump (.inl 0)⟩

-- All four replies lead to the silent loop. The left graph can still
-- expose its pending request at the actual start.
private def askThenSpin : TableRTL 1 3 :=
  { spin with
    row := fun i => if i = 1 then Row.ask true (.inl 0) (.inl 0) else spin.row i }

private def pendingOnly : Flat.Sentence :=
  ⟨3, 1, 1, Flat.encode askThenSpin, Flat.encode spin⟩

private theorem pendingAdmitted : pendingOnly.Admitted := by
  unfold Flat.Sentence.Admitted
  decide

private def pendingWitness : Witness 3 := ⟨false, 1, .pending true false, true⟩

example : pendingOnly.check = some false := by decide

private theorem pendingFound :
    Flat.counterexample? pendingOnly.left pendingOnly.right = some pendingWitness := rfl

private theorem pendingTagged :
    (.error (true, false), 1) ∈ (tagged.evaluate pendingOnly.left.erase false).outcomes ∧
      (.error (true, false), 1) ∉ (tagged.evaluate pendingOnly.right.erase false).outcomes :=
  Flat.Monadic.counterexample_tagged pendingOnly pendingAdmitted (w := pendingWitness) pendingFound

example : Silmaril.Elgot.ITree.Handler Unit Events :=
  (TraceInstitution.allRepliesModel Source.Handled.signature).step

example : Silmaril.Elgot.ITree.Interpret.Handler Events Trace :=
  Flat.Monadic.taggedHandler

example :
    let interpret := fold (E := Events) (m := Trace) (A := Result) Flat.Monadic.taggedHandler
    (.error (true, false), 1) ∈ (interpret (Flat.run pendingOnly.left false)).outcomes ∧
      (.error (true, false), 1) ∉ (interpret (Flat.run pendingOnly.right false)).outcomes := by
  dsimp only
  have left : Flat.admit? pendingOnly.left = some askThenSpin := Flat.admit_iff.mpr rfl
  have right : Flat.admit? pendingOnly.right = some spin := Flat.admit_iff.mpr rfl
  rw [Flat.Monadic.fold_eq_tagged left, Flat.Monadic.fold_eq_tagged right]
  exact pendingTagged

end Silmaril.Isotope.Bridge.RetainedBitRTL.Regression
