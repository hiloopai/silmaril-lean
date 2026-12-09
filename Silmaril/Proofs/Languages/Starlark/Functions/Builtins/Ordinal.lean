module

public import Silmaril.Languages.Starlark.Functions.Builtins.Ordinal.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem count_eq {cursor : RuneCursor} {total : Nat} (ran : Ordinal.Counts cursor total) (seen : Nat) :
    Ordinal.countFrom cursor seen = total + seen := by
  induction ran generalizing seen with
  | endOfText stop => rw [Ordinal.countFrom, (runeSteps_iff ..).mp stop, Nat.zero_add]
  | next step _ ih =>
    rw [Ordinal.countFrom, (runeSteps_iff ..).mp step]
    change Ordinal.countFrom _ (seen + 1) = _
    rw [ih]
    omega

private theorem count_exists (cursor : RuneCursor) : ∃ total, Ordinal.Counts cursor total := by
  cases step : cursor.advance with
  | none => exact ⟨0, .endOfText ((runeSteps_iff ..).mpr step)⟩
  | some read =>
    obtain ⟨rune, rest⟩ := read
    obtain ⟨count, ran⟩ := count_exists rest
    exact ⟨count + 1, .next ((runeSteps_iff ..).mpr step) ran⟩
termination_by cursor.bytesLeft
decreasing_by exact cursor.advance_decreases step

theorem ordinalCounts_iff (cursor : RuneCursor) (result : Nat) :
    Ordinal.Counts cursor result ↔ Ordinal.countFrom cursor 0 = result := by
  refine ⟨fun ran => count_eq ran 0, ?_⟩
  intro eq
  obtain ⟨count, ran⟩ := count_exists cursor
  exact ((count_eq ran 0).symm.trans eq) ▸ ran

theorem readsTextOrdinal_iff (cursor : RuneCursor) (result : Except Error Nat) :
    Ordinal.ReadsText cursor result ↔ Ordinal.text cursor = result := by
  constructor
  · intro read
    cases read with
    | empty step => simp only [Ordinal.text, (runeSteps_iff ..).mp step]
    | single step stop => simp only [Ordinal.text, (runeSteps_iff ..).mp step, (runeSteps_iff ..).mp stop]
    | multiple step next suffix =>
      simp only [Ordinal.text, (runeSteps_iff ..).mp step, (runeSteps_iff ..).mp next, count_eq suffix 2]
  · rintro rfl
    cases first : cursor.advance with
    | none =>
      simp only [Ordinal.text, first]
      exact .empty ((runeSteps_iff ..).mpr first)
    | some step =>
      obtain ⟨rune, rest⟩ := step
      cases second : rest.advance with
      | none =>
        simp only [Ordinal.text, first, second]
        exact .single ((runeSteps_iff ..).mpr first) ((runeSteps_iff ..).mpr second)
      | some step =>
        obtain ⟨next, tail⟩ := step
        obtain ⟨count, ran⟩ := count_exists tail
        simp only [Ordinal.text, first, second, count_eq ran 2]
        exact .multiple ((runeSteps_iff ..).mpr first) ((runeSteps_iff ..).mpr second) ran

theorem readsBinaryOrdinal_iff (payload : Array UInt8) (result : Except Error Nat) :
    Ordinal.ReadsBinary payload result ↔ Ordinal.binary payload = result := by
  constructor
  · intro ran
    cases ran with
    | single only =>
      obtain ⟨fields⟩ := payload
      change fields = [_] at only
      subst fields
      rfl
    | length many =>
      have notOne : payload.size ≠ 1 := by simpa using many
      simp [Ordinal.binary, notOne]
  · rintro rfl
    obtain ⟨fields⟩ := payload
    cases fields with
    | nil => exact .length (by decide)
    | cons first rest =>
      cases rest with
      | nil => exact .single rfl
      | cons second rest =>
        have len : (first :: second :: rest).length ≠ 1 := by simp
        have eq : Ordinal.binary ⟨first :: second :: rest⟩ = .error (.ordBytesLength (first :: second :: rest).length) := by
          simp [Ordinal.binary]
        rw [eq]
        exact .length len

theorem ordinals_iff (state : State) (value : Value) (out : Outcome Value) :
    Ordinals state value out ↔ ordAt value state = out := by
  constructor
  · intro ran
    cases ran with
    | wrongType text bytes => simp only [ordAt, ordResult, text, bytes]; rfl
    | text text read => simp only [ordAt, ordResult, text, (readsTextOrdinal_iff ..).mp read]
    | binary text bytes read => simp only [ordAt, ordResult, text, bytes, (readsBinaryOrdinal_iff ..).mp read]
  · rintro rfl
    cases text : value.stringBytes? with
    | some bytes =>
      simp only [ordAt, ordResult, text]
      exact .text text ((readsTextOrdinal_iff ..).mpr rfl)
    | none =>
      cases binary : value.bytes? with
      | none =>
        simp only [ordAt, ordResult, text, binary]
        exact .wrongType text binary
      | some bytes =>
        simp only [ordAt, ordResult, text, binary]
        exact .binary text binary ((readsBinaryOrdinal_iff ..).mpr rfl)

theorem ordAt_state (value : Value) (state : State) :
    (match ordAt value state with | .ok _ final | .error _ final => final) = state := by
  unfold ordAt
  cases ordResult value <;> rfl

theorem ordCalls_iff (state : State) (actual : Actual) (out : Outcome Value) :
    OrdCalls state actual out ↔ invoke .ord actual state = out := by
  have arity (values : List Value) (bad : values.length ≠ 1) :
      invoke .ord ⟨values, []⟩ state = .error (.builtinArity .ord 1 1 values.length) state := by
    cases values with
    | nil => rfl
    | cons first rest => cases rest with
      | nil => exact (bad rfl).elim
      | cons second rest => rfl
  constructor
  · intro ran
    cases ran with
    | keyword => rfl
    | arity bad => exact arity _ bad
    | ordinal ran => exact (ordinals_iff ..).mp ran
  · rintro rfl
    obtain ⟨values, keywords⟩ := actual
    cases keywords with
    | cons key rest => obtain ⟨name, value⟩ := key; exact .keyword
    | nil =>
      cases values with
      | nil => exact .arity (by decide)
      | cons first rest =>
        cases rest with
        | nil => exact .ordinal ((ordinals_iff ..).mpr rfl)
        | cons second rest => exact .arity (by simp)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
