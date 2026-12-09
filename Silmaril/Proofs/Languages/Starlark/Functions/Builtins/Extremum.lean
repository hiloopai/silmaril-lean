module

public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Comparison.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions (Actual)
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

variable {kind : ExtremumKind} {calls : Value → State → Outcome Value → Prop} {key : Value → Meaning Value}

private theorem chooses_iff (kind : ExtremumKind) (heap : Heap) (new : Candidate) (best : Option Candidate)
    (out : Except Error Candidate) : ChoosesExtremum kind heap new best out ↔ chooseExtremum kind heap new best = out := by
  constructor
  · intro ran
    cases ran with
    | first => rfl
    | better compared | keep compared | fault compared =>
      simp only [chooseExtremum, bind, Except.bind, (Comparison.orderedAt_iff ..).mp compared]
      all_goals rfl
  · intro ran
    subst out
    cases best with
    | none => exact .first
    | some selected =>
      simp only [chooseExtremum, bind, Except.bind]
      cases compared : Comparison.orderedAt heap kind.order Comparison.defaultDepth new.2 selected.2 with
      | error => exact .fault ((Comparison.orderedAt_iff ..).mpr compared)
      | ok improved =>
        cases improved
        · exact .keep ((Comparison.orderedAt_iff ..).mpr compared)
        · exact .better ((Comparison.orderedAt_iff ..).mpr compared)

theorem scansExtremum_iff (agree : ∀ v s o, calls v s o ↔ key v s = o)
    (fuel : Nat) (cursor : SequentialCursor) (best : Option Candidate) (s : State) (out : Outcome Value) :
    (∃ visits, ScansExtremum kind calls fuel cursor best s visits out) ↔ scanExtremum kind key fuel cursor best s = out := by
  constructor
  · rintro ⟨_, ran⟩
    induction ran with
    | @spent cursor _ _ remaining =>
      have notEnd : cursor.exhausted = false := by
        cases h : cursor.exhausted
        · rfl
        · exact (remaining ((sequentialExhausted_iff cursor).mp h)).elim
      simp only [scanExtremum, notEnd]; rfl
    | exactEnd ended => simp only [scanExtremum, (sequentialExhausted_iff _).mpr ended, ite_true]
    | exhausted ended => simp only [scanExtremum, (sequentialSteps_iff ..).mp ended]
    | keyFault advanced failed =>
      simp only [scanExtremum, (sequentialSteps_iff ..).mp advanced, (agree ..).mp failed, bind, EStateM.bind]
    | compareFault advanced returned compared =>
      simp only [scanExtremum, (sequentialSteps_iff ..).mp advanced, (agree ..).mp returned, bind, EStateM.bind,
        (chooses_iff ..).mp compared]
    | step advanced returned compared _ ih =>
      simp only [scanExtremum, (sequentialSteps_iff ..).mp advanced, (agree ..).mp returned, bind, EStateM.bind,
        (chooses_iff ..).mp compared, ih]
  · rintro rfl
    induction fuel generalizing cursor best s with
    | zero =>
      simp only [scanExtremum]
      cases h : cursor.exhausted
      · exact ⟨[], .spent (fun next => Bool.noConfusion (h.symm.trans ((sequentialExhausted_iff _).mpr next)))⟩
      · exact ⟨[], .exactEnd ((sequentialExhausted_iff _).mp h)⟩
    | succ fuel ih =>
      simp only [scanExtremum]
      cases advance : cursor.advance with
      | none => exact ⟨[], .exhausted ((sequentialSteps_iff ..).mpr advance)⟩
      | some yielded =>
        obtain ⟨item, rest⟩ := yielded
        have step := (sequentialSteps_iff ..).mpr advance
        simp only [bind, EStateM.bind]
        cases returned : key item s with
        | error => exact ⟨_, .keyFault step ((agree ..).mpr returned)⟩
        | ok value reached =>
          dsimp only
          cases compared : chooseExtremum kind reached.heap (item, value) best with
          | error => exact ⟨_, .compareFault step ((agree ..).mpr returned) ((chooses_iff ..).mpr compared)⟩
          | ok chosen =>
            obtain ⟨_, more⟩ := ih rest (some chosen) reached
            exact ⟨_, .step step ((agree ..).mpr returned) ((chooses_iff ..).mpr compared) more⟩

theorem extremizes_iff (agree : ∀ v s o, calls v s o ↔ key v s = o)
    (input : ExtremumInput) (s : State) (out : Outcome Value) :
    Extremizes kind calls input s out ↔ extremumAt kind key input s = out := by
  constructor
  · intro ran
    cases ran with
    | acquireFault bad => simp only [extremumAt, bind, EStateM.bind, bad]
    | scan acquired scanned =>
      simp only [extremumAt, bind, EStateM.bind, acquired, (scansExtremum_iff agree ..).mp ⟨_, scanned⟩]
  · intro eq
    subst out
    simp only [extremumAt, bind, EStateM.bind]
    cases acquired : acquireExtremum kind input s with
    | error => exact .acquireFault acquired
    | ok pair reached =>
      obtain ⟨guard, cursor⟩ := pair
      obtain ⟨_, ran⟩ := (scansExtremum_iff agree ..).mpr rfl
      exact .scan acquired ran

theorem extremizes_mono {runs : Value → State → Outcome Value → Prop}
    (lift : ∀ v s o, calls v s o → runs v s o) {input : ExtremumInput} {s : State} {out : Outcome Value}
    (ran : Extremizes kind calls input s out) : Extremizes kind runs input s out := by
  have scan {fuel : Nat} {cursor : SequentialCursor} {best : Option Candidate} {start : State}
      {visits : List Value} {out : Outcome Value}
      (h : ScansExtremum kind calls fuel cursor best start visits out) : ScansExtremum kind runs fuel cursor best start visits out := by
    induction h with
    | spent h => exact .spent h
    | exactEnd h => exact .exactEnd h
    | exhausted h => exact .exhausted h
    | keyFault a h => exact .keyFault a (lift _ _ _ h)
    | compareFault a h c => exact .compareFault a (lift _ _ _ h) c
    | step a h c _ ih => exact .step a (lift _ _ _ h) c ih
  cases ran with
  | acquireFault h => exact .acquireFault h
  | scan a h => exact .scan a (scan h)

theorem extremumCalls_iff (kind : ExtremumKind) (actual : Actual) (s : State) (out : Outcome Value) :
    ExtremumCalls kind actual s out ↔ extremumCall kind actual s = out := by
  have idKey (v : Value) (s : State) (o : Outcome Value) : IdentityKey v s o ↔ (pure v : Meaning Value) s = o := eq_comm
  constructor
  · intro ran
    cases ran with
    | invalid err | noInterpreter err => simp only [extremumCall, err]; rfl
    | identity input ran => simp only [extremumCall, input, (extremizes_iff idKey ..).mp ran]
  · intro ran
    subst out
    unfold extremumCall
    cases h : unpackExtremum kind actual with
    | error => exact .invalid h
    | ok parsed =>
      obtain ⟨input, selected⟩ := parsed
      cases selected with
      | none => exact .identity h ((extremizes_iff idKey ..).mpr rfl)
      | some => exact .noInterpreter h

private theorem acquire_preserves (kind : ExtremumKind) (input : ExtremumInput) (s : State) :
    finishState (acquireExtremum kind input s) = s := by
  have other (value : Value) : finishState (acquireExtremumOther kind value s) = s := by
    have same := acquireIterator_finishState value s
    unfold acquireExtremumOther
    cases h : acquireIterator value s with
    | ok pair next => cases pair; simpa only [h, finishState] using same
    | error error final => cases error <;> simpa only [h, finishState] using same
  cases input with
  | positionals => rfl
  | iterable source =>
    cases source with
    | dict address =>
      rw [acquireExtremum, map_finishState]
      exact projectCell_finishState address (fun | .dict rows => some rows | _ => none) s
    | stringCodepoints => rfl
    | _ => rw [acquireExtremum] <;> first | apply other | intro _ _ eq; cases eq | intro _ eq; cases eq

theorem extremum_iterators (kind : ExtremumKind) (key : Value → Meaning Value) (input : ExtremumInput) (s : State) :
    (finishState (extremumAt kind key input s)).iterators = s.iterators := by
  have same := acquire_preserves kind input s
  simp only [extremumAt, bind, EStateM.bind]
  cases h : acquireExtremum kind input s with
  | error => simpa only [h, finishState] using congrArg State.iterators same
  | ok pair reached =>
    obtain ⟨guard, cursor⟩ := pair
    rw [h] at same
    change reached = s at same
    subst reached
    dsimp only
    cases scanExtremum kind key extremumBudget cursor none (enterIterator s guard) <;> rfl

theorem scan_exit_state {fuel : Nat} {cursor : SequentialCursor} {best : Option Candidate} {s : State}
    {visits : List Value} {out : Outcome Value} (run : ScansExtremum kind calls fuel cursor best s visits out) :
    finishState out = s ∨ ∃ v before last, calls v before last ∧ finishState out = finishState last := by
  induction run with
  | spent => exact .inl rfl
  | exactEnd | exhausted =>
    rename_i best _ _
    cases best <;> exact .inl rfl
  | keyFault _ called => exact .inr ⟨_, _, _, called, rfl⟩
  | compareFault _ called _ => exact .inr ⟨_, _, _, called, rfl⟩
  | step _ called _ _ ih =>
    rcases ih with same | last
    · exact .inr ⟨_, _, _, called, same⟩
    · exact .inr last

private theorem identityScan_state {fuel : Nat} {cursor : SequentialCursor} {best : Option Candidate}
    {s : State} {visits : List Value} {out : Outcome Value} (run : ScansExtremum kind IdentityKey fuel cursor best s visits out) :
    finishState out = s := by
  induction run with
  | spent => rfl
  | exactEnd | exhausted => rename_i best _ _; cases best <;> rfl
  | keyFault _ returned => cases returned
  | compareFault _ returned _ => cases returned; rfl
  | step _ returned _ _ ih => cases returned; exact ih

theorem identityExtremum_state (kind : ExtremumKind) (input : ExtremumInput) (s : State) :
    finishState (extremumAt kind pure input s) = s := by
  have idKey (v : Value) (s : State) (o : Outcome Value) : IdentityKey v s o ↔ (pure v : Meaning Value) s = o := eq_comm
  generalize eq : extremumAt kind pure input s = result
  have ran := (extremizes_iff idKey input s result).mpr eq
  have same := acquire_preserves kind input s
  cases ran with
  | acquireFault h => simpa only [h, finishState] using same
  | @scan guard cursor reached visits out h scanned =>
    simp only [h, finishState] at same
    subst reached
    have kept := identityScan_state scanned
    cases guard <;> cases out <;> cases kept <;> rfl

private theorem finish_reference {kind : ExtremumKind} {best : Option Candidate} {s final : State} {item : Value}
    (ok : finishExtremum kind best s = .ok item final) : ∃ chosen, best = some chosen ∧ item = chosen.1 := by
  cases best with
  | none => cases ok
  | some selected =>
    obtain ⟨value, key⟩ := selected
    cases ok
    exact ⟨_, rfl, rfl⟩

theorem scan_reference {fuel : Nat} {cursor : SequentialCursor} {best : Option Candidate}
    {s final : State} {visits : List Value} {item : Value}
    (run : ScansExtremum kind calls fuel cursor best s visits (.ok item final)) :
    item ∈ visits ∨ ∃ chosen, best = some chosen ∧ item = chosen.1 := by
  generalize eq : (EStateM.Result.ok item final : Outcome Value) = result at run
  induction run generalizing item final with
  | spent | keyFault | compareFault => cases eq
  | exactEnd | exhausted => exact .inr (finish_reference eq.symm)
  | step _ _ picked _ ih =>
    rcases ih eq with fromRest | ⟨selected, same, selectedItem⟩
    · exact .inl (List.mem_cons_of_mem _ fromRest)
    · cases same
      cases picked with
      | first | better => exact .inl (selectedItem ▸ List.mem_cons_self)
      | keep => exact .inr ⟨_, rfl, selectedItem⟩

theorem scan_visits_prefix {fuel : Nat} {cursor : SequentialCursor} {best : Option Candidate}
    {s : State} {visits : List Value} {out : Outcome Value}
    (run : ScansExtremum kind calls fuel cursor best s visits out) :
    visits.length ≤ fuel ∧ ∃ tail, cursor.collect = visits ++ tail := by
  induction run with
  | spent | exactEnd | exhausted => exact ⟨Nat.zero_le _, _, rfl⟩
  | keyFault advanced _ | compareFault advanced _ _ =>
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), _, sequential_collect_next advanced⟩
  | step advanced _ _ _ ih =>
    obtain ⟨bounded, tail, listed⟩ := ih
    exact ⟨Nat.succ_le_succ bounded, tail, (sequential_collect_next advanced).trans (congrArg (List.cons _) listed)⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
