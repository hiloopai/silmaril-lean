module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringJoin.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

private theorem pieces_eq {cursor : Cursor} {out : Except Error (List (Array UInt8))}
    (ran : JoinPieces cursor out) (reversed : List (Array UInt8)) :
    collectJoinPieces cursor reversed = out.map (reversed.reverse ++ ·) := by
  induction ran generalizing reversed with
  | done step =>
    rw [collectJoinPieces, step]
    simp [Except.map]
  | badType step invalid =>
    rw [collectJoinPieces, step]
    simp [invalid, Except.map]
  | @part cursor rest value bytes out step observed _ ih =>
    rw [collectJoinPieces, step]
    simp only [observed]
    change collectJoinPieces rest (bytes :: reversed) = _
    rw [ih]
    cases out <;> simp [Except.map, List.reverse_cons, List.append_assoc]

private theorem pieces_total (cursor : Cursor) : ∃ out, JoinPieces cursor out := by
  cases step : cursor.advance with
  | none => exact ⟨_, .done step⟩
  | some item =>
    obtain ⟨value, rest⟩ := item
    cases observed : value.stringBytes? with
    | none => exact ⟨_, .badType step observed⟩
    | some bytes =>
      obtain ⟨_, ran⟩ := pieces_total rest
      exact ⟨_, .part step observed ran⟩
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases step

private theorem join_fold (separator first : Array UInt8) (rest : List (Array UInt8)) :
    (rest.foldl (fun out piece => (out ++ separator) ++ piece) first).toList =
      separator.toList.intercalate ((first :: rest).map Array.toList) := by
  induction rest generalizing first with
  | nil => simp
  | cons next rest ih =>
    rw [List.foldl_cons, ih]
    cases rest <;> simp [List.intercalate_cons_cons, List.append_assoc]

theorem joinedBytes_toList (separator : Array UInt8) (pieces : List (Array UInt8)) :
    (joinedBytes separator pieces).toList = separator.toList.intercalate (pieces.map Array.toList) := by
  cases pieces with
  | nil => rfl
  | cons first rest => exact join_fold separator first rest

private theorem byte_size (separator : Array UInt8) (pieces : List (Array UInt8)) :
    joinedByteSize separator pieces =
      (separator.toList.intercalate (pieces.map Array.toList)).length := by
  induction pieces with
  | nil => simp [joinedByteSize]
  | cons first rest ih =>
    cases rest with
    | nil => simp [joinedByteSize]
    | cons next tail =>
      simp only [List.map_cons] at ih ⊢
      rw [List.intercalate_cons_cons]
      simp only [List.length_append, Array.length_toList, ← ih]
      simp [joinedByteSize, Nat.mul_succ]
      omega

private theorem result_eq {separator : Array UInt8} {cursor : Cursor} {out : Except Error Value}
    (ran : JoinResults separator cursor out) : stringJoinQuery separator cursor = out := by
  cases ran with
  | elementError pieces =>
    simp [stringJoinQuery, pieces_eq pieces [], Except.map, bind, Except.bind]
  | tooLarge pieces bytes size =>
    simp [stringJoinQuery, pieces_eq pieces [], Except.map, bind, Except.bind, checkSequenceSize,
      byte_size, bytes, Nat.not_le.mpr size]
  | @joined pieces bytes collected intercalated size =>
    have rendered : joinedBytes separator pieces = bytes.toArray := by
      apply Array.ext'
      simpa using (joinedBytes_toList separator pieces).trans intercalated
    simp [stringJoinQuery, pieces_eq collected [], Except.map, bind, Except.bind, checkSequenceSize,
      byte_size, intercalated, size, rendered]
    rfl

private theorem result_total (separator : Array UInt8) (cursor : Cursor) :
    ∃ out, JoinResults separator cursor out := by
  obtain ⟨result, pieces⟩ := pieces_total cursor
  cases result with
  | error => exact ⟨_, .elementError pieces⟩
  | ok parts =>
    by_cases fits : (separator.toList.intercalate (parts.map Array.toList)).length ≤ sequenceSizeLimit
    · exact ⟨_, .joined pieces rfl fits⟩
    · exact ⟨_, .tooLarge pieces rfl (Nat.lt_of_not_ge fits)⟩

private theorem join_eq {state : State} {separator : Array UInt8} {source : Value} {out : Outcome Value}
    (ran : StringJoins state separator source out) : stringJoinAt separator source state = out := by
  cases ran with
  | notIterable read => simp [stringJoinAt, read]
  | readError read other => simp [stringJoinAt, read, other]
  | @cursor guard cursor reached result read scan =>
    rw [stringJoinAt, read]
    change restoreIterators reached.iterators
      (fromExcept (stringJoinQuery separator cursor) (enterIterator reached guard)) = _
    rw [result_eq scan]
    cases result <;> cases guard <;> rfl

theorem stringJoins_iff_stringJoinAt (state : State) (separator : Array UInt8) (source : Value) (out : Outcome Value) :
    StringJoins state separator source out ↔ stringJoinAt separator source state = out := by
  constructor
  · exact join_eq
  · intro eq
    suffices ∃ reached, StringJoins state separator source reached by
      obtain ⟨_, ran⟩ := this
      exact ((join_eq ran).symm.trans eq) ▸ ran
    cases read : acquireIterator source state with
    | error error reached =>
      by_cases wrong : error = .notIterable
      · subst error
        exact ⟨_, .notIterable read⟩
      · exact ⟨_, .readError read wrong⟩
    | ok pair _ =>
      obtain ⟨guard, cursor⟩ := pair
      obtain ⟨_, ran⟩ := result_total separator cursor
      exact ⟨_, .cursor read ran⟩

theorem stringJoinAt_finishState (separator : Array UInt8) (source : Value) (state : State) :
    finishState (stringJoinAt separator source state) = state := by
  have unchanged : finishState (acquireIterator source state) = state := by
    cases source <;> simp [acquireIterator, iterationSource, map_finishState, listElements,
      tupleElements, dictEntries, projectCell_finishState] <;> rfl
  have kept {out : Outcome Value} (ran : StringJoins state separator source out) :
      finishState out = state := by
    cases ran with
    | notIterable read | readError read _ => simpa only [read, finishState] using unchanged
    | @cursor guard cursor reached result read _ =>
      cases result <;> simpa only [read, finishState] using unchanged
  exact kept ((stringJoins_iff_stringJoinAt state separator source _).mpr rfl)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
