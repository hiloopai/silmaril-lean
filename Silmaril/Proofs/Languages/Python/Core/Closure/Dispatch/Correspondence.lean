module

public import Silmaril.Languages.Python.Core.Closure.Dispatch.Defs
public import Silmaril.Languages.Python.Core.Closure.Call.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Core.Closure.Dispatch

open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Dispatch

variable {Body Continuation : Layout → Type} {table : CodeTable Body}

theorem resolve_iff {ref : CodeRef} {definition : Definition Body ref.layout} :
    resolve table ref = .ok definition ↔ Resolves table ref definition := by
  constructor
  · intro resolved
    cases found : table ref.key with
    | none => simp [resolve, found] at resolved
    | some entry =>
      have layout : entry.layout = ref.layout := by
        by_contra different
        simp [resolve, found, different] at resolved
      obtain ⟨actual, body⟩ := entry
      change actual = ref.layout at layout
      subst actual
      simp [resolve, found] at resolved
      subst body
      exact found
  · intro found
    change table ref.key = some ⟨ref.layout, definition⟩ at found
    simp [resolve, found]

variable {callee : Value} {arguments : List Value} {heap : Heap}
  {caller : Call.Saved Continuation} {stack : List (Call.Saved Continuation)}
  {active : Active Body Continuation}

theorem dispatch_sound (launched : dispatch table callee arguments heap caller stack = .ok active) :
    Dispatches table arguments heap caller stack callee active := by
  cases callee with
  | none => simp [dispatch] at launched
  | int value => simp [dispatch] at launched
  | bool value => simp [dispatch] at launched
  | float64 value => simp [dispatch] at launched
  | text value | bytes value | localModule value => simp [dispatch] at launched
  | flatList items | dictionaryView items | dictionaryViewData _ _ | stockSet items | stockSetData items | updateSequence items | exceptionTypeTuple items | tuple items | functionTuple _ _ | tupleObject items | collectedTuple items | dictionary items | dictionaryData items | namespaceDictionaryData items => simp [dispatch] at launched
  | closureTuple _ | closureCell _ | closureTupleData _ | listPairTuple _ | assertionTuple _ | classMethod _ => simp [dispatch] at launched
  | linkedInstanceData _ _ | tupleIterator _ | listIterator _ | tupleIteratorData _ | listIteratorData _
  | rangeRef _ _ | rangeState _ _ | liveIterator _ | liveIteratorData _ => simp [dispatch] at launched
  | flatListData _ _ | nestedListData _ _ => simp [dispatch] at launched
  | exceptionClass _ | generatorFunction _ | classMethodAccess _ => simp [dispatch] at launched
  | exceptionInstance value | stockObject value | linkedInstance value | linkedClass value | boundMethod value => simp [dispatch] at launched
  | stockObjectClass | stockTypeClass | assertEqualHelper | assertIsHelper | assertIsNotHelper | assertTrueHelper | assertFalseHelper | assertFailHelper | stockHasattr | stockIsinstance | stockBuiltin _ | stockStrClass | stockBoolClass | stockListClass | stockDictClass | stockSetClass | assertInHelper | assertNotInHelper | stockIterator _ | boundIteratorNext _ | boundDictionary _ _ | assertRaisesHelper _ => simp [dispatch] at launched
  | function fn =>
    cases resolved : resolve table fn.code with
    | error error => simp [dispatch, resolved] at launched
    | ok definition =>
      cases prepared : prepareInputs id packPositionals fn definition arguments heap with
      | error error => simp [dispatch, resolved, bindDefinition, prepared] at launched
      | ok inputs =>
        obtain ⟨supplied, reached⟩ := inputs
        cases bound : Call.bindPositional definition.parameters supplied (fn.freshFrame reached) with
        | error error => simp [dispatch, resolved, bindDefinition, prepared, bound] at launched
        | ok environment =>
          simp [dispatch, resolved, bindDefinition, prepared, bound] at launched
          subst active
          obtain ⟨arity, writes⟩ := Call.bind_iff.mp bound
          exact .function (resolve_iff.mp resolved) prepared arity writes

theorem dispatch_complete (launched : Dispatches table arguments heap caller stack callee active) :
    dispatch table callee arguments heap caller stack = .ok active := by
  cases launched with
  | @function fn definition environment supplied reached code prepared arity writes =>
    have expected : Call.bindPositional definition.parameters supplied (fn.freshFrame reached) =
        .ok environment := Call.bind_iff.mpr ⟨arity, writes⟩
    simp [dispatch, resolve_iff.mpr code, bindDefinition, prepared, expected]

end Silmaril.Proofs.Languages.Python.Core.Closure.Dispatch
