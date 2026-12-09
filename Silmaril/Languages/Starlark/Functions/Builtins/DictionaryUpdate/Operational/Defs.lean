module

public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryUpdate.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor acquireIterator enterIterator restoreIterators)

/-- Read and guard the destination before validating the proposed key. -/
inductive UpdateWrites (state : State) (address : Address) (key value : Lists.Value) : Outcome Unit → Prop where
  | dangling : state.heap[address]? = none →
      UpdateWrites state address key value (.error (.danglingAddress address) state)
  | frozen {contents : Contents} : state.heap[address]? = some ⟨contents, true⟩ →
      UpdateWrites state address key value (.error (.frozen address) state)
  | active {contents : Contents} : state.heap[address]? = some ⟨contents, false⟩ →
      address ∈ state.iterators → UpdateWrites state address key value (.error (.activeIteration address) state)
  | wrongKind {contents : Contents} : state.heap[address]? = some ⟨contents, false⟩ →
      address ∉ state.iterators → (∀ rows, contents ≠ .dict rows) →
      UpdateWrites state address key value (.error (.wrongCellKind address) state)
  | invalidKey {rows : List Entry} {error : Error} : state.heap[address]? = some ⟨.dict rows, false⟩ →
      address ∉ state.iterators → state.keyOf key = .error error →
      UpdateWrites state address key value (.error error state)
  | stored {rows : List Entry} {code : Key} : state.heap[address]? = some ⟨.dict rows, false⟩ →
      address ∉ state.iterators → state.keyOf key = .ok code →
      UpdateWrites state address key value (.ok ()
        { state with heap := state.heap.setIfInBounds address ⟨.dict (putEntry ⟨key, code, value⟩ rows), false⟩ })

inductive UpdateRows (address : Address) : State → List (Lists.Value × Lists.Value) → Outcome Unit → Prop where
  | done {state : State} : UpdateRows address state [] (.ok () state)
  | failed {state reached : State} {key value : Lists.Value} {rest : List (Lists.Value × Lists.Value)} {error : Error} :
      UpdateWrites state address key value (.error error reached) →
      UpdateRows address state ((key, value) :: rest) (.error error reached)
  | next {state reached : State} {key value : Lists.Value} {rest : List (Lists.Value × Lists.Value)} {out : Outcome Unit} :
      UpdateWrites state address key value (.ok () reached) → UpdateRows address reached rest out →
      UpdateRows address state ((key, value) :: rest) out

inductive UpdateKeywords (address : Address) (state : State) (keywords : List (String × Lists.Value)) :
    Outcome Lists.Value → Prop where
  | writeError {error : Error} {reached : State} :
      UpdateRows address state (keywords.map fun (name, value) => (.string name, value))
        (.error error reached) →
      UpdateKeywords address state keywords (.error error reached)
  | duplicate {name : String} {reached : State} :
      UpdateRows address state (keywords.map fun (name, value) => (.string name, value)) (.ok () reached) →
      repeatedUpdateKeyword [] (keywords.map Prod.fst) = some name →
      UpdateKeywords address state keywords (.error (.multipleArgumentValues name) reached)
  | done {reached : State} :
      UpdateRows address state (keywords.map fun (name, value) => (.string name, value)) (.ok () reached) →
      repeatedUpdateKeyword [] (keywords.map Prod.fst) = none →
      UpdateKeywords address state keywords (.ok (.scalar .none) reached)

inductive UpdatePairReads (state : State) (index : Nat) (pair : Lists.Value) :
    Outcome (Option Address × (Lists.Value × Lists.Value)) → Prop where
  | invalid {reached : State} : acquireIterator pair state = .error .notIterable reached →
      UpdatePairReads state index pair (.error (.dictionaryUpdatePairType index pair) reached)
  | readError {error : Error} {reached : State} : error ≠ .notIterable →
      acquireIterator pair state = .error error reached →
      UpdatePairReads state index pair (.error error reached)
  | length {guard : Option Address} {cursor : Cursor} {reached : State} :
      acquireIterator pair state = .ok (guard, cursor) reached → updatePairFields cursor = none →
      UpdatePairReads state index pair (.error (.dictionaryUpdatePairLength index cursor.remaining) reached)
  | fields {guard : Option Address} {cursor : Cursor} {reached : State} {key value : Lists.Value} :
      acquireIterator pair state = .ok (guard, cursor) reached →
      updatePairFields cursor = some (key, value) →
      UpdatePairReads state index pair (.ok (guard, key, value) reached)

/-- Validate each yielded pair before its write. The acquired pair guards
remain active until the enclosing update exits. -/
inductive UpdatePairs (address : Address) (keywords : List (String × Lists.Value)) :
    Cursor → Nat → State → Outcome Lists.Value → Prop where
  | done {cursor : Cursor} {index : Nat} {state : State} {out : Outcome Lists.Value} :
      cursor.advance = none → UpdateKeywords address state keywords out →
      UpdatePairs address keywords cursor index state out
  | pairError {cursor rest : Cursor} {index : Nat} {pair : Lists.Value} {state reached : State} {error : Error} :
      cursor.advance = some (pair, rest) → UpdatePairReads state index pair (.error error reached) →
      UpdatePairs address keywords cursor index state (.error error reached)
  | writeError {cursor rest : Cursor} {index : Nat} {pair key value : Lists.Value} {guard : Option Address}
      {state read reached : State} {error : Error} :
      cursor.advance = some (pair, rest) → UpdatePairReads state index pair (.ok (guard, key, value) read) →
      UpdateWrites (enterIterator read guard) address key value (.error error reached) →
      UpdatePairs address keywords cursor index state (.error error reached)
  | next {cursor rest : Cursor} {index : Nat} {pair key value : Lists.Value} {guard : Option Address}
      {state read reached : State} {out : Outcome Lists.Value} :
      cursor.advance = some (pair, rest) → UpdatePairReads state index pair (.ok (guard, key, value) read) →
      UpdateWrites (enterIterator read guard) address key value (.ok () reached) →
      UpdatePairs address keywords rest (index + 1) reached out →
      UpdatePairs address keywords cursor index state out

inductive UpdateSources (address : Address) (state : State) (keywords : List (String × Lists.Value)) :
    Option Lists.Value → Outcome Lists.Value → Prop where
  | keywords {out : Outcome Lists.Value} : UpdateKeywords address state keywords out →
      UpdateSources address state keywords none out
  | mappingReadError {mapping : Address} {error : Error} {reached : State} :
      dictEntries mapping state = .error error reached →
      UpdateSources address state keywords (some (.dict mapping)) (.error error reached)
  | mappingWriteError {mapping : Address} {rows : List Entry} {read reached : State} {error : Error} :
      dictEntries mapping state = .ok rows read →
      UpdateRows address read (rows.map fun row => (row.key, row.value)) (.error error reached) →
      UpdateSources address state keywords (some (.dict mapping)) (.error error reached)
  | mapping {mapping : Address} {rows : List Entry} {read reached : State} {out : Outcome Lists.Value} :
      dictEntries mapping state = .ok rows read →
      UpdateRows address read (rows.map fun row => (row.key, row.value)) (.ok () reached) →
      UpdateKeywords address reached keywords out → UpdateSources address state keywords (some (.dict mapping)) out
  | invalid {source : Lists.Value} {reached : State} : (∀ mapping, source ≠ .dict mapping) →
      acquireIterator source state = .error .notIterable reached →
      UpdateSources address state keywords (some source) (.error (.builtinType (.dictUpdate address) source) reached)
  | iteratorError {source : Lists.Value} {error : Error} {reached : State} :
      (∀ mapping, source ≠ .dict mapping) → error ≠ .notIterable →
      acquireIterator source state = .error error reached →
      UpdateSources address state keywords (some source) (.error error reached)
  | pairs {source : Lists.Value} {guard : Option Address} {cursor : Cursor} {read : State} {out : Outcome Lists.Value} :
      (∀ mapping, source ≠ .dict mapping) → acquireIterator source state = .ok (guard, cursor) read →
      UpdatePairs address keywords cursor 0 (enterIterator read guard) out →
      UpdateSources address state keywords (some source) (restoreIterators read.iterators out)

inductive DictUpdates (address : Address) (state : State) : Actual → Outcome Lists.Value → Prop where
  | none {keywords : List (String × Lists.Value)} {out : Outcome Lists.Value} :
      UpdateSources address state keywords none out → DictUpdates address state ⟨[], keywords⟩ out
  | one {keywords : List (String × Lists.Value)} {source : Lists.Value} {out : Outcome Lists.Value} :
      UpdateSources address state keywords (some source) out → DictUpdates address state ⟨[source], keywords⟩ out
  | extra {keywords : List (String × Lists.Value)} {first second : Lists.Value} {rest : List Lists.Value} :
      DictUpdates address state ⟨first :: second :: rest, keywords⟩
        (.error (.builtinArity (.dictUpdate address) 0 1 (first :: second :: rest).length) state)

end Silmaril.Languages.Starlark.Functions.Builtins
