module

public import Silmaril.Proofs.Languages.Starlark.Functions.Lowering.Atoms
public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryUpdate.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Lowering

open Silmaril.Languages.Starlark.Functions (Actual)
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
  (Cursor acquireIterator enterIterator finishState restoreIterators)

private theorem updateRowsAction (address : Address) (rows : List (Value × Value)) :
    FrameAction (writeUpdateRows address rows) := by
  induction rows with
  | nil => exact actionPure ()
  | cons row rest ih =>
    obtain ⟨key, value⟩ := row
    exact actionBind (writeDictAction address key value) (fun () => ih)

private theorem updateKeywordsAction (address : Address) (keywords : List (String × Value)) :
    FrameAction (updateKeywords address keywords) := by
  unfold updateKeywords
  apply actionBind (updateRowsAction address _)
  intro _
  cases repeatedUpdateKeyword [] (keywords.map Prod.fst)
  · exact actionPure _
  · exact actionThrow _

private theorem readUpdatePairAction (index : Nat) (pair : Value) : FrameAction (readUpdatePair index pair) := by
  constructor
  · intro state bindings
    simp only [readUpdatePair, (acquireAction pair).1 state bindings]
    cases acquireIterator pair state with
    | error => rfl
    | ok acquired _ =>
      obtain ⟨guard, cursor⟩ := acquired
      cases fields : updatePairFields cursor <;> simp only [mapFrame, fields]
  · intro state
    have kept := (acquireAction pair).2 state
    unfold readUpdatePair
    cases read : acquireIterator pair state with
    | error =>
      rw [read] at kept
      exact kept
    | ok acquired _ =>
      rw [read] at kept
      obtain ⟨guard, cursor⟩ := acquired
      cases fields : updatePairFields cursor <;> simpa only [fields, finishState] using kept

private theorem enterAction {α : Type} {act : Meaning α} (frame : FrameAction act) (guard : Option Address) :
    FrameAction (fun state => act (enterIterator state guard)) := by
  cases guard with
  | none => exact frame
  | some address =>
    exact ⟨fun state bindings => frame.1 (enterIterator state (some address)) bindings,
      fun state => frame.2 (enterIterator state (some address))⟩

private theorem restoreAction {α : Type} {act : Meaning α} (frame : FrameAction act) :
    FrameAction (fun state => restoreIterators state.iterators (act state)) := by
  constructor
  · intro state bindings
    change restoreIterators state.iterators (act (rebind state bindings)) =
      mapFrame (rebind · bindings) (restoreIterators state.iterators (act state))
    rw [frame.1 state bindings]
    cases act state <;> rfl
  · intro state
    have kept := frame.2 state
    change SameScope (finishState (restoreIterators state.iterators (act state))) state
    cases reached : act state <;> rw [reached] at kept <;> exact kept

private theorem updateCursorAction (address : Address) (keywords : List (String × Value))
    (cursor : Cursor) (index : Nat) : FrameAction (updatePairCursor address keywords cursor index) := by
  cases step : cursor.advance with
  | none =>
    have eq : updatePairCursor address keywords cursor index = updateKeywords address keywords := by
      funext state
      rw [updatePairCursor, step]
    exact eq ▸ updateKeywordsAction address keywords
  | some item =>
    obtain ⟨pair, rest⟩ := item
    let write (item : Option Address × (Value × Value)) : Meaning Value :=
      fun state => (writeDict address item.2.1 item.2.2 >>= fun () =>
        updatePairCursor address keywords rest (index + 1)) (enterIterator state item.1)
    have eq : updatePairCursor address keywords cursor index = (readUpdatePair index pair >>= write) := by
      funext state
      rw [updatePairCursor, step]
      simp only [bind, EStateM.bind, Outcome.resume]
      cases readUpdatePair index pair state with
      | error => rfl
      | ok item reached =>
        obtain ⟨guard, key, value⟩ := item
        simp only [write, bind, EStateM.bind]
        cases writeDict address key value (enterIterator reached guard) <;> rfl
    rw [eq]
    apply actionBind (readUpdatePairAction index pair)
    intro item
    exact enterAction (actionBind (writeDictAction address item.2.1 item.2.2)
      (fun () => updateCursorAction address keywords rest (index + 1))) item.1
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases step

private theorem updateIterableAction (address : Address) (source : Value) (keywords : List (String × Value)) :
    FrameAction (updateIterable address source keywords) := by
  have run (guard : Option Address) (cursor : Cursor) :=
    restoreAction (enterAction (updateCursorAction address keywords cursor 0) guard)
  constructor
  · intro state bindings
    simp only [updateIterable, (acquireAction source).1 state bindings]
    cases acquireIterator source state with
    | error => rfl
    | ok acquired reached =>
      obtain ⟨guard, cursor⟩ := acquired
      exact (run guard cursor).1 reached bindings
  · intro state
    have kept := (acquireAction source).2 state
    unfold updateIterable
    cases read : acquireIterator source state with
    | error =>
      rw [read] at kept
      exact kept
    | ok acquired reached =>
      rw [read] at kept
      obtain ⟨guard, cursor⟩ := acquired
      have returned := (run guard cursor).2 reached
      exact ⟨returned.1.trans kept.1, returned.2.trans kept.2⟩

private theorem updateAtAction (address : Address) (source : Option Value) (keywords : List (String × Value)) :
    FrameAction (updateAt address source keywords) := by
  cases source with
  | none => exact updateKeywordsAction address keywords
  | some value =>
    cases value <;> simp only [updateAt]
    case dict mapping =>
      exact actionBind (actionDict mapping) fun rows =>
        actionBind (updateRowsAction address (rows.map fun row => (row.key, row.value))) fun () =>
          updateKeywordsAction address keywords
    all_goals exact updateIterableAction address _ keywords

theorem updateCallAction (address : Address) (actual : Actual) : FrameAction (updateCall address actual) := by
  obtain ⟨positional, keywords⟩ := actual
  rcases positional with _ | ⟨source, _ | ⟨second, rest⟩⟩
  · exact updateAtAction address none keywords
  · exact updateAtAction address (some source) keywords
  · exact actionThrow _

end Silmaril.Proofs.Languages.Starlark.Functions.Lowering
