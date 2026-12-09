module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Defs
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator

open Silmaril.Languages.Starlark.Lists (Address Heap Entry State Value findEntry)
open Silmaril.Languages.Starlark.Lists.GoDictionary
open Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator
open Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction (Related)
open Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple (profileWith)
open Silmaril.Languages.Starlark.Lists.Comparison (dictionaryEntries lookupDictionary)

private theorem insertRow_related (heap : Heap) (seed : TextHash.Seed)
    (before after : Deletion.Table × List Entry) (row : Entry)
    (related : Related heap (profileWith heap (some seed)) before.1 before.2 (some seed))
    (inserted : insertRow heap seed before row = some after) :
    Related heap (profileWith heap (some seed)) after.1 after.2 (some seed) := by
  cases admitted : profileWith heap (some seed) row.key with
  | none => simp [insertRow, admitted] at inserted
  | some query =>
    obtain ⟨next, physical, updated⟩ := Abstraction.set_agrees heap _ before.1 before.2 row.key
      row.value query (Abstraction.Tuple.coherent_of_stable _ _ (Abstraction.Tuple.stable_refl _))
      related admitted
    simp [insertRow, admitted, physical, Except.toOption] at inserted
    subst after
    exact updated

private theorem replay_related (heap : Heap) (seed : TextHash.Seed) (rows : List Entry)
    (before after : Deletion.Table × List Entry)
    (related : Related heap (profileWith heap (some seed)) before.1 before.2 (some seed))
    (replayed : rows.foldlM (insertRow heap seed) before = some after) :
    Related heap (profileWith heap (some seed)) after.1 after.2 (some seed) := by
  induction rows generalizing before with
  | nil =>
    have same : before = after := Option.some.inj replayed
    subst after
    exact related
  | cons row later ih =>
    cases inserted : insertRow heap seed before row with
    | none => simp [List.foldlM_cons, inserted] at replayed
    | some next =>
      exact ih next (insertRow_related heap seed before next row related inserted)
        (by simpa [List.foldlM_cons, inserted] using replayed)

theorem build_related (heap : Heap) (seed : TextHash.Seed) (rows : List Entry)
    (table : Deletion.Table) (built : build heap seed rows = some table) :
    Related heap (profileWith heap (some seed)) table rows (some seed) := by
  cases replayed : rows.foldlM (insertRow heap seed) (Deletion.Table.empty, []) with
  | none => simp [build, replayed] at built
  | some after =>
    obtain ⟨next, entries⟩ := after
    by_cases same : entries = rows
    · subst entries
      simp [build, replayed] at built
      subst next
      exact replay_related heap seed rows (Deletion.Table.empty, []) (table, rows)
        (Abstraction.empty_related heap _) replayed
    · simp [build, replayed, same] at built

theorem lookup_admitted (seed : TextHash.Seed) (state : State) (address : Address)
    (key : Value) (rows : List Entry) (table : Deletion.Table) (query : Abstraction.KeyObservation)
    (live : dictionaryEntries state.heap address = .ok rows)
    (admitted : profileWith state.heap (some seed) key = some query)
    (built : build state.heap seed rows = some table) :
    lookup seed state address key = .ok (findEntry query.code rows) ∧
      lookupDictionary state.heap address key = .ok (findEntry query.code rows) := by
  have laws := Abstraction.Tuple.coherent_of_stable (seed := some seed) state.heap state.heap
    (Abstraction.Tuple.stable_refl _)
  have code : ({ heap := state.heap } : State).keyOf key = .ok query.code := laws.canonical key query admitted
  have probe := Abstraction.lookup_agrees state.heap _ table rows key query laws
    (build_related state.heap seed rows table built) admitted
  simp [lookup, lookupDictionary, live, code, admitted, built, probe,
    bind, Except.bind, pure, Except.pure, Except.mapError]

theorem lookup_refines (seed : TextHash.Seed) (state : State) (address : Address) (key : Value) :
    match lookup seed state address key with
    | .ok found => lookupDictionary state.heap address key = .ok found
    | .error (.runtime error) => lookupDictionary state.heap address key = .error error
    | .error (.outside _) => True := by
  cases live : dictionaryEntries state.heap address with
  | error error => simp [lookup, lookupDictionary, live, bind, Except.bind, Except.mapError]
  | ok rows =>
    cases code : ({ heap := state.heap } : State).keyOf key with
    | error error =>
      simp [lookup, lookupDictionary, live, code, bind, Except.bind, Except.mapError]
    | ok keyCode =>
      cases admitted : profileWith state.heap (some seed) key with
      | none => simp [lookup, live, code, admitted, bind, Except.bind, Except.mapError]
      | some query =>
        cases built : build state.heap seed rows with
        | none => simp [lookup, live, code, admitted, built, bind, Except.bind, Except.mapError]
        | some table =>
          obtain ⟨physical, canonical⟩ := lookup_admitted seed state address key rows table query
            live admitted built
          rw [physical]
          exact canonical

end Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator
