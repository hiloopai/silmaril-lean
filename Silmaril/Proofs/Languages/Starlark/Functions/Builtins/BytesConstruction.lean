module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesConstruction.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesConstruction

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem transcodeRuns (cursor : RuneCursor) : ∃ bytes, TranscodesBytes cursor bytes := by
  cases read : cursor.advance with
  | none => exact ⟨_, .eof ((runeSteps_iff ..).mpr read)⟩
  | some pair =>
    obtain ⟨c, rest⟩ := pair
    obtain ⟨_, ran⟩ := transcodeRuns rest
    exact ⟨_, .step ((runeSteps_iff ..).mpr read) ran⟩
termination_by cursor.bytesLeft
decreasing_by exact RuneCursor.advance_decreases read

private theorem transcodeSound {cursor bytes} (ran : TranscodesBytes cursor bytes) :
    ∀ acc, transcodeBytes.go cursor acc = acc.reverse ++ bytes := by
  induction ran with
  | eof read => intro acc; rw [transcodeBytes.go, (runeSteps_iff ..).mp read]; simp
  | step read _ ih =>
    intro acc
    rw [transcodeBytes.go, (runeSteps_iff ..).mp read]
    dsimp only
    rw [ih]
    simp [List.append_assoc]

theorem transcodesBytes_iff (cursor : RuneCursor) (bytes : List UInt8) :
    TranscodesBytes cursor bytes ↔ transcodeBytes cursor = bytes.toArray := by
  have sound : ∀ xs, TranscodesBytes cursor xs → transcodeBytes cursor = xs.toArray := by
    intro xs ran
    simp [transcodeBytes, transcodeSound ran []]
  refine ⟨sound bytes, fun eq => ?_⟩
  obtain ⟨xs, ran⟩ := transcodeRuns cursor
  have same := (sound xs ran).symm.trans eq
  exact (List.toArray_inj same) ▸ ran

private theorem byteRuns (index : Nat) (value : Value) : ReadsByte index value (bytesElement index value) := by
  have reject (noInt : ∀ i : Int, value ≠ .scalar (.int i)) : ReadsByte index value (bytesElement index value) := by
    have eq : bytesElement index value = .error (.bytesElementType index value) := by
      cases value with
      | scalar s => cases s <;> simp_all [bytesElement]
      | _ => rfl
    exact eq ▸ (ReadsByte.type noInt)
  cases value with
  | scalar s =>
    cases s with
    | int i =>
      by_cases lower : 0 ≤ i
      · by_cases upper : i ≤ 255
        · simpa [bytesElement, lower, upper] using ReadsByte.integer (index := index) lower upper
        · simpa [bytesElement, upper] using ReadsByte.above (index := index) (Int.lt_of_not_ge upper)
      · simpa [bytesElement, lower] using ReadsByte.below (index := index) (Int.lt_of_not_ge lower)
    | _ => exact reject (by intro _ impossible; cases impossible)
  | _ => exact reject (by intro _ impossible; cases impossible)

theorem readsByte_iff (index : Nat) (value : Value) (out : Except Error UInt8) :
    ReadsByte index value out ↔ bytesElement index value = out := by
  refine ⟨fun ran => ?_, fun eq => eq ▸ byteRuns index value⟩
  cases ran with
  | integer lower upper => simp [bytesElement, lower, upper]
  | below lower => simp [bytesElement, Int.not_le.mpr lower]
  | above upper => simp [bytesElement, Int.not_le.mpr upper]
  | type noInt =>
    cases value with
    | scalar s => cases s <;> simp_all [bytesElement]
    | _ => rfl

private theorem scanRuns (fuel : Nat) (cursor : Cursor) (index : Nat) : ∃ out, ScansBytes fuel cursor index out := by
  induction fuel generalizing cursor index with
  | zero =>
    cases atEnd : cursor.exhausted
    · exact ⟨_, .cutoff atEnd⟩
    · exact ⟨_, .done atEnd⟩
  | succ fuel ih =>
    cases step : cursor.advance with
    | none => exact ⟨_, .done ((cursor_exhausted_iff _).mpr step)⟩
    | some pair =>
      obtain ⟨value, rest⟩ := pair
      cases read : bytesElement index value with
      | error error => exact ⟨_, .fault step ((readsByte_iff ..).mpr read)⟩
      | ok byte =>
        obtain ⟨_, ran⟩ := ih rest (index + 1)
        exact ⟨_, .step step ((readsByte_iff ..).mpr read) ran⟩

private theorem scanSound {fuel cursor index out} (ran : ScansBytes fuel cursor index out) :
    ∀ acc, scanBytes fuel cursor index acc = out.map (fun tail => (acc.reverse ++ tail).toArray) := by
  induction ran with
  | @done fuel cursor index atEnd =>
    intro acc
    cases fuel with
    | zero => simp [scanBytes, atEnd, Except.map]
    | succ fuel => simp [scanBytes, (cursor_exhausted_iff _).mp atEnd, Except.map]
  | cutoff live => intro acc; simp [scanBytes, live, Except.map]
  | fault step read => simp [scanBytes, step, (readsByte_iff ..).mp read, bind, Except.bind, Except.map]
  | step step read _ ih =>
    intro acc
    simp only [scanBytes, step, (readsByte_iff ..).mp read, bind, Except.bind]
    rw [ih]
    cases ‹Except Error (List UInt8)› <;> simp [Except.map, List.append_assoc]

theorem scansBytes_iff (fuel : Nat) (cursor : Cursor) (index : Nat) (out : Except Error (List UInt8)) :
    ScansBytes fuel cursor index out ↔ scanBytes fuel cursor index [] = out.map List.toArray := by
  have sound : ∀ r, ScansBytes fuel cursor index r → scanBytes fuel cursor index [] = r.map List.toArray := by
    intro r read
    simpa using scanSound read []
  refine ⟨sound out, fun eq => ?_⟩
  obtain ⟨r, read⟩ := scanRuns fuel cursor index
  have same := (sound r read).symm.trans eq
  have identified : r = out := by
    cases r <;> cases out <;> simp_all [Except.map]
  exact identified ▸ read

private theorem sequenceProcedure (source : Value) (admitted : bytesSequence source = true) :
    bytesAt source = (do
      let (guard, cursor) ← acquireIterator source
      fun state => restoreIterators state.iterators (bytesFromCursor cursor (enterIterator state guard))) := by
  cases source <;> simp_all [bytesSequence, bytesAt]

private theorem sequenceExit (state : State) (guard : Option Address) (cursor : Cursor) :
    restoreIterators state.iterators (bytesFromCursor cursor (enterIterator state guard)) = bytesFromCursor cursor state := by
  unfold bytesFromCursor
  cases (scanBytes bytesSequenceLimit cursor 0 []).map Value.bytes <;> cases guard <;> rfl

private theorem buildsSound {state source out} (ran : BuildsBytes state source out) : bytesAt source state = out := by
  cases ran with
  | binary | text => rfl
  | raw read => rw [bytesAt, (transcodesBytes_iff ..).mp read]; rfl
  | elems walk =>
    simp only [bytesAt, bytesFromCursor, (scansBytes_iff ..).mp walk]
    cases ‹Except Error (List UInt8)› <;> rfl
  | unsupported notBinary notText notSequence notElems =>
    cases source <;> simp_all [bytesAt, bytesSequence, Value.bytes?, Value.stringBytes?] <;> rfl
  | acquisitionFault admits acquire => simp [sequenceProcedure _ admits, bind, EStateM.bind, acquire]
  | sequence admits acquire walk =>
    simp only [sequenceProcedure _ admits, bind, EStateM.bind, acquire]
    rw [sequenceExit]
    simp only [bytesFromCursor, (scansBytes_iff ..).mp walk]
    cases ‹Except Error (List UInt8)› <;> rfl

private theorem buildsRun (state : State) (source : Value) : BuildsBytes state source (bytesAt source state) := by
  by_cases admitted : bytesSequence source = true
  · have kept := acquireIterator_finishState source state
    cases read : acquireIterator source state with
    | error error reached =>
      simp only [read, finishState] at kept
      subst reached
      have ran := BuildsBytes.acquisitionFault admitted read
      exact (buildsSound ran).symm ▸ ran
    | ok pair reached =>
      simp only [read, finishState] at kept
      subst reached
      obtain ⟨guard, cursor⟩ := pair
      obtain ⟨_, walk⟩ := scanRuns bytesSequenceLimit cursor 0
      have ran := BuildsBytes.sequence admitted read walk
      exact (buildsSound ran).symm ▸ ran
  · have notSequence : bytesSequence source = false := by
      cases h : bytesSequence source <;> simp_all
    have reject (noBinary : source.bytes? = none) (noText : source.stringBytes? = none)
        (notElems : ∀ payload, source ≠ .bytesElems payload) :=
      BuildsBytes.unsupported (state := state) noBinary noText notSequence notElems
    cases source with
    | string => exact .text
    | bytes => exact .binary
    | bytesElems payload =>
      obtain ⟨_, walk⟩ := scanRuns bytesSequenceLimit (BytesElems.cursor payload) 0
      have ran := BuildsBytes.elems (state := state) walk
      exact (buildsSound ran).symm ▸ ran
    | rawString raw =>
      obtain ⟨_, walked⟩ := transcodeRuns ⟨⟨raw.bytes⟩, 0⟩
      have ran := BuildsBytes.raw (state := state) walked
      exact (buildsSound ran).symm ▸ ran
    | list | tuple => simp [bytesSequence] at admitted
    | _ => have ran := reject rfl rfl (by intro _ eq; cases eq); exact (buildsSound ran).symm ▸ ran

theorem buildsBytes_iff (state : State) (source : Value) (out : Outcome Value) :
    BuildsBytes state source out ↔ bytesAt source state = out :=
  ⟨buildsSound, fun eq => eq ▸ buildsRun state source⟩

theorem bytesCalls_iff (state : State) (actual : Actual) (out : Outcome Value) :
    BytesCalls state actual out ↔ bytesCall actual state = out := by
  have arity (positional : List Value) (wrong : positional.length ≠ 1) :
      bytesCall ⟨positional, []⟩ state = .error (.builtinArity .bytesConvert 1 1 positional.length) state := by
    cases positional with
    | nil => rfl
    | cons first rest => cases rest <;> simp_all [bytesCall, unpackBytes, bind, EStateM.bind, fromExcept] <;> rfl
  constructor
  · intro ran
    cases ran with
    | keyword => rfl
    | arity wrong => exact arity _ wrong
    | build ran => exact buildsSound ran
  · intro run
    obtain ⟨positional, keywords⟩ := actual
    cases keywords with
    | cons item rest => obtain ⟨name, value⟩ := item; exact run ▸ BytesCalls.keyword
    | nil =>
      match positional with
      | [] => exact run ▸ BytesCalls.arity (by simp)
      | [value] => exact .build ((buildsBytes_iff ..).mpr run)
      | _ :: _ :: _ => exact run ▸ BytesCalls.arity (by simp)

theorem bytesCall_state (state : State) (actual : Actual) : finishState (bytesCall actual state) = state := by
  have specified {out} (ran : BytesCalls state actual out) : finishState out = state := by
    cases ran with
    | keyword | arity => rfl
    | build ran =>
      cases ran with
      | binary | text | raw | unsupported | acquisitionFault => rfl
      | sequence | elems => cases ‹Except Error (List UInt8)› <;> rfl
  exact specified ((bytesCalls_iff state actual _).mpr rfl)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.BytesConstruction
