module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryConstructor.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Zip.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.IntConversion.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.BytesConstruction.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringHash.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Ordinal.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Fail.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Report.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Matches.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Freeze.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.FloatConversion.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.ListSearch.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringAffix.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringSearch.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCase.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCaseConversion.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringFormat.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringJoin.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringPartition.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringRemoveAffix.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryStr.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringReplace.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringSplit.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringSplitLines.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringStrip.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringWhitespace.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Add.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Remove.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Clear.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Pop.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Superset.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Subset.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Update.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor CursorCollects RuneCursor RuneCollects RuneTests ExtendsFields acquireIterator isIterable truth)

@[expose] def IsCollection : Lists.Value → Prop
  | .list _ | .tuple _ | .dict _ | .range _ | .stringElems _ | .stringElemOrds _ => True
  | _ => False

/-- Obtain the ordered items of a collection. Dictionaries yield keys;
ranges derive their elements by cursor steps. -/
inductive Items (id : Builtin) (state : State) :
    Lists.Value → Outcome (List Lists.Value) → Prop where
  | list (address : Address) : Items id state (.list address) (listElements address state)
  | tuple (address : Address) : Items id state (.tuple address) (tupleElements address state)
  | dict (address : Address) : Items id state (.dict address)
      (Outcome.resume (dictEntries address state) fun entries => pure (entries.map Entry.key))
  | range {span : RangeValue} {values : List Lists.Value} :
      CursorCollects (Cursor.ofRange span) values → Items id state (.range span) (.ok values state)
  | stringElems {bytes : Array UInt8} {values : List Lists.Value} :
      StringElements bytes.toList values → Items id state (.stringElems bytes) (.ok values state)
  | stringElemOrds (bytes : Array UInt8) :
      Items id state (.stringElemOrds bytes)
        (.ok (bytes.toList.map fun byte => .scalar (.int byte.toNat)) state)
  | codepoints {ordinal bytes values} : id ≠ .len → RuneCollects ordinal ⟨⟨bytes⟩, 0⟩ values →
      Items id state (.stringCodepoints ordinal bytes) (.ok values state)
  | bytesElems {payload result} : id = .list → BytesElems.Collects payload result →
      Items id state (.bytesElems payload) (fromExcept result state)
  | bytesElemsUnsupported {payload} : id ≠ .list →
      Items id state (.bytesElems payload) (.error (.builtinType id (.bytesElems payload)) state)
  | noLength {ordinal bytes} : id = .len →
      Items id state (.stringCodepoints ordinal bytes) (.error (.builtinType id (.stringCodepoints ordinal bytes)) state)
  | invalid {value : Lists.Value} : ¬ IsCollection value → runeView? value = none →
      (∀ payload, value ≠ .bytesElems payload) → Items id state value (.error (.builtinType id value) state)

/-- The reached truth tests of one cursor, ending at exhaustion, a decisive item, or an error. -/
inductive TruthScans (stop : Bool) : Cursor → State → Outcome Lists.Value → Prop where
  | done {cursor : Cursor} {state : State} :
      cursor.advance = none → TruthScans stop cursor state (.ok (boolValue (!stop)) state)
  | decisive {cursor rest : Cursor} {value : Lists.Value} {s t : State} :
      cursor.advance = some (value, rest) → truth value s = .ok stop t →
      TruthScans stop cursor s (.ok (boolValue stop) t)
  | next {cursor rest : Cursor} {value : Lists.Value} {s t : State} {out : Outcome Lists.Value} :
      cursor.advance = some (value, rest) → truth value s = .ok (!stop) t →
      TruthScans stop rest t out → TruthScans stop cursor s out
  | failed {cursor rest : Cursor} {value : Lists.Value} {s t : State} {error : Error} :
      cursor.advance = some (value, rest) → truth value s = .error error t →
      TruthScans stop cursor s (.error error t)

/-- Acquire the iterable before testing any items. Heap read failures retain their own category. -/
inductive Quantifies (id : Builtin) (stop : Bool) (state : State) (value : Lists.Value) :
    Outcome Lists.Value → Prop where
  | runes {ordinal : Bool} {cursor : RuneCursor} {flag : Bool} :
      runeView? value = some (ordinal, cursor) → RuneTests ordinal stop cursor flag →
      Quantifies id stop state value (.ok (boolValue flag) state)
  | scan {guard : Option Address} {cursor : Cursor} {next : State} {out : Outcome Lists.Value} :
      runeView? value = none → acquireIterator value state = .ok (guard, cursor) next →
      TruthScans stop cursor next out → Quantifies id stop state value out
  | nonIterable {next : State} :
      runeView? value = none → acquireIterator value state = .error .notIterable next →
      Quantifies id stop state value (.error (.builtinType id value) next)
  | readError {error : Error} {next : State} :
      runeView? value = none → acquireIterator value state = .error error next → error ≠ .notIterable →
      Quantifies id stop state value (.error error next)

/-- Validate the iterable carrier before any receiver cell check. The guarded
list edit handles reading and collecting the source after that check. -/
inductive Extends (state : State) (address : Address) (source : Lists.Value) :
    Outcome Lists.Value → Prop where
  | type : isIterable source = false →
      Extends state address source (.error (.builtinType (.listExtend address) source) state)
  | edit {out : Outcome Unit} : isIterable source = true →
      ListEdits state address (ExtendsFields state source) out →
      Extends state address source (Outcome.resume out fun () => pure (.scalar .none))

/-- The reached canonical lookup distinguishes a hit, a miss and an error.
It has no mutation guard and preserves the store. -/
inductive DictGets (state : State) (address : Address) (key fallback : Lists.Value) :
    Outcome Lists.Value → Prop where
  | hit {entry : Entry} : Comparison.DictionaryLookup state.heap address key (.ok (some entry)) →
      DictGets state address key fallback (.ok entry.value state)
  | miss : Comparison.DictionaryLookup state.heap address key (.ok none) →
      DictGets state address key fallback (.ok fallback state)
  | failed {error : Error} : Comparison.DictionaryLookup state.heap address key (.error error) →
      DictGets state address key fallback (.error error state)

/-- Allocate pairs in row order using the checked immutable tuple rule. -/
inductive SnapshotPairs : State → List Entry → List Lists.Value → State → Prop where
  | empty (state : State) : SnapshotPairs state [] [] state
  | pair {state next final : State} {row : Entry} {rows : List Entry} {pairs : List Lists.Value} :
      allocateTuple [row.key, row.value] state = .ok (.tuple state.heap.size) next →
      SnapshotPairs next rows pairs final →
      SnapshotPairs state (row :: rows) (.tuple state.heap.size :: pairs) final

inductive SnapshotFields (state : State) (rows : List Entry) :
    DictSnapshot → List Lists.Value → State → Prop where
  | keys : SnapshotFields state rows .keys (rows.map Entry.key) state
  | values : SnapshotFields state rows .values (rows.map Entry.value) state
  | items {pairs : List Lists.Value} {final : State} :
      SnapshotPairs state rows pairs final → SnapshotFields state rows .items pairs final

/-- Read the canonical rows once. A failed read allocates nothing. -/
inductive Snapshots (state : State) (address : Address) (kind : DictSnapshot) :
    Outcome Lists.Value → Prop where
  | readError {error : Error} : Comparison.dictionaryEntries state.heap address = .error error →
      Snapshots state address kind (.error error state)
  | read {rows : List Entry} {fields : List Lists.Value} {next : State} :
      Comparison.dictionaryEntries state.heap address = .ok rows →
      SnapshotFields state rows kind fields next →
      Snapshots state address kind (allocate fields next)

/-- The outer list follows the fresh pair cells for items and is the only
new cell for keys and values. -/
@[expose] def snapshotListAddress (kind : DictSnapshot) (base : Address) (rows : List Entry) : Address :=
  base + if kind = .items then rows.length else 0

@[expose] def snapshotPairRefs (base : Address) : List Entry → List Lists.Value
  | [] => []
  | _ :: rows => .tuple base :: snapshotPairRefs (base + 1) rows

@[expose] def snapshotListFields (kind : DictSnapshot) (base : Address) (rows : List Entry) : List Lists.Value :=
  match kind with
  | .keys => rows.map Entry.key
  | .values => rows.map Entry.value
  | .items => snapshotPairRefs base rows

/-- Observe the ordered shallow fields of each new pair. -/
@[expose] def snapshotPairCells (heap : Heap) (base : Address) : List Entry → Prop
  | [] => True
  | row :: rows =>
    heap.tupleFields base = .ok [row.key, row.value] ∧ snapshotPairCells heap (base + 1) rows

structure SnapshotLayout (kind : DictSnapshot) (base : Address) (rows : List Entry) (heap : Heap) : Prop where
  outer : heap[snapshotListAddress kind base rows]? =
    some ⟨.list (snapshotListFields kind base rows), false⟩
  pairs : kind = .items → snapshotPairCells heap base rows

/-- Delete only the first matching row, or retain all rows on a miss. -/
inductive ErasesEntry (code : Key) : List Entry → Option Entry → List Entry → Prop where
  | empty : ErasesEntry code [] none []
  | reached {row : Entry} {rest : List Entry} : row.keyCode = code →
      ErasesEntry code (row :: rest) (some row) rest
  | kept {row : Entry} {rest survivors : List Entry} {found : Option Entry} : row.keyCode ≠ code →
      ErasesEntry code rest found survivors → ErasesEntry code (row :: rest) found (row :: survivors)

/-- Pop checks mutability first, validates the key, then returns or removes
the reached entry. Only a hit changes dictionary storage. -/
inductive DictPops (state : State) (address : Address) (key : Lists.Value)
    (fallback : Option Lists.Value) : Outcome Lists.Value → Prop where
  | dangling : state.heap[address]? = none →
      DictPops state address key fallback (.error (.danglingAddress address) state)
  | frozen {contents : Contents} : state.heap[address]? = some ⟨contents, true⟩ →
      DictPops state address key fallback (.error (.frozen address) state)
  | active {contents : Contents} : state.heap[address]? = some ⟨contents, false⟩ →
      address ∈ state.iterators → DictPops state address key fallback (.error (.activeIteration address) state)
  | wrongKind {contents : Contents} : state.heap[address]? = some ⟨contents, false⟩ →
      address ∉ state.iterators → (∀ rows, contents ≠ .dict rows) →
      DictPops state address key fallback (.error (.wrongCellKind address) state)
  | keyError {rows : List Entry} {error : Error} : state.heap[address]? = some ⟨.dict rows, false⟩ →
      address ∉ state.iterators → state.keyOf key = .error error →
      DictPops state address key fallback (.error error state)
  | hit {rows survivors : List Entry} {entry : Entry} {code : Key} :
      state.heap[address]? = some ⟨.dict rows, false⟩ → address ∉ state.iterators →
      state.keyOf key = .ok code → ErasesEntry code rows (some entry) survivors →
      DictPops state address key fallback (.ok entry.value
        { state with heap := state.heap.setIfInBounds address ⟨.dict survivors, false⟩ })
  | miss {rows survivors : List Entry} {code : Key} :
      state.heap[address]? = some ⟨.dict rows, false⟩ → address ∉ state.iterators →
      state.keyOf key = .ok code → ErasesEntry code rows none survivors →
      DictPops state address key fallback (match fallback with
        | some value => .ok value state
        | none => .error (.missingKey key) state)

/-- Setdefault looks up the key first. Only a miss checks the guards and
inserts the exact supplied key and value at the end of the live rows. -/
inductive DictSetDefaults (state : State) (address : Address) (key fallback : Lists.Value) :
    Outcome Lists.Value → Prop where
  | readError {error : Error} : Comparison.DictionaryLookup state.heap address key (.error error) →
      DictSetDefaults state address key fallback (.error error state)
  | hit {entry : Entry} : Comparison.DictionaryLookup state.heap address key (.ok (some entry)) →
      DictSetDefaults state address key fallback (.ok entry.value state)
  | frozenMiss {rows : List Entry} : Comparison.DictionaryLookup state.heap address key (.ok none) →
      state.heap[address]? = some ⟨.dict rows, true⟩ →
      DictSetDefaults state address key fallback (.error (.frozen address) state)
  | activeMiss {rows : List Entry} : Comparison.DictionaryLookup state.heap address key (.ok none) →
      state.heap[address]? = some ⟨.dict rows, false⟩ → address ∈ state.iterators →
      DictSetDefaults state address key fallback (.error (.activeIteration address) state)
  | inserted {rows : List Entry} {code : Key} : state.heap[address]? = some ⟨.dict rows, false⟩ →
      address ∉ state.iterators → state.keyOf key = .ok code → Comparison.LooksUp code rows none →
      DictSetDefaults state address key fallback (.ok fallback
        { state with heap := state.heap.setIfInBounds address ⟨.dict (rows ++ [⟨key, code, fallback⟩]), false⟩ })

/-- Select the head of the live ordered rows. Empty dictionaries fail before
the mutation guards. A successful removal allocates one pair in the edited store. -/
inductive DictPopItems (state : State) (address : Address) : Outcome Lists.Value → Prop where
  | dangling : state.heap[address]? = none →
      DictPopItems state address (.error (.danglingAddress address) state)
  | wrongKind {cell : Cell} : state.heap[address]? = some cell →
      (∀ rows, cell.contents ≠ .dict rows) →
      DictPopItems state address (.error (.wrongCellKind address) state)
  | empty {frozen : Bool} : state.heap[address]? = some ⟨.dict [], frozen⟩ →
      DictPopItems state address (.error (.emptyDictionary address) state)
  | frozen {row : Entry} {rows : List Entry} :
      state.heap[address]? = some ⟨.dict (row :: rows), true⟩ →
      DictPopItems state address (.error (.frozen address) state)
  | active {row : Entry} {rows : List Entry} :
      state.heap[address]? = some ⟨.dict (row :: rows), false⟩ → address ∈ state.iterators →
      DictPopItems state address (.error (.activeIteration address) state)
  | removed {row : Entry} {rows : List Entry} :
      state.heap[address]? = some ⟨.dict (row :: rows), false⟩ → address ∉ state.iterators →
      DictPopItems state address (allocateTuple [row.key, row.value]
        { state with heap := state.heap.setIfInBounds address ⟨.dict rows, false⟩ })

/-- Checked native integer conversion for the signed 64-bit method profile. -/
inductive ListMethodIndices (overflow : Int → Error) : Lists.Value → Except Error Int → Prop where
  | notInt {value : Lists.Value} : (∀ n, value ≠ .scalar (.int n)) →
      ListMethodIndices overflow value (.error .indexType)
  | overflow {index : Int} : ¬ (-9223372036854775808 ≤ index ∧ index ≤ 9223372036854775807) →
      ListMethodIndices overflow (.scalar (.int index)) (.error (overflow index))
  | explicit {index : Int} : -9223372036854775808 ≤ index ∧ index ≤ 9223372036854775807 →
      ListMethodIndices overflow (.scalar (.int index)) (.ok index)

/-- The optional index is checked before any mutation guard. -/
inductive ListPopIndices (length : Nat) : Option Lists.Value → Except Error (Fin length) → Prop where
  | last : ListPopIndices length none (normalizeIndex length (.scalar (.int (Int.ofNat length - 1))))
  | supplied {value : Lists.Value} {converted : Except Error Int} :
      ListMethodIndices .listPopIndexOverflow value converted →
      ListPopIndices length (some value) (converted.bind fun index => normalizeIndex length (.scalar (.int index)))

/-- Resolve the reached index before checking mutability. A successful
removal retains the original element and changes just the list cell. -/
inductive ListPops (state : State) (address : Address) (index : Option Lists.Value) :
    Outcome Lists.Value → Prop where
  | dangling : state.heap[address]? = none →
      ListPops state address index (.error (.danglingAddress address) state)
  | wrongKind {cell : Cell} : state.heap[address]? = some cell → (∀ fields, cell.contents ≠ .list fields) →
      ListPops state address index (.error (.wrongCellKind address) state)
  | badIndex {fields : List Lists.Value} {frozen : Bool} {error : Error} :
      state.heap[address]? = some ⟨.list fields, frozen⟩ →
      ListPopIndices fields.length index (.error error) →
      ListPops state address index (.error error state)
  | frozen {fields : List Lists.Value} {position : Fin fields.length} :
      state.heap[address]? = some ⟨.list fields, true⟩ → ListPopIndices fields.length index (.ok position) →
      ListPops state address index (.error (.frozen address) state)
  | active {fields : List Lists.Value} {position : Fin fields.length} :
      state.heap[address]? = some ⟨.list fields, false⟩ → ListPopIndices fields.length index (.ok position) →
      address ∈ state.iterators → ListPops state address index (.error (.activeIteration address) state)
  | removed {fields : List Lists.Value} {position : Fin fields.length} :
      state.heap[address]? = some ⟨.list fields, false⟩ → ListPopIndices fields.length index (.ok position) →
      address ∉ state.iterators → ListPops state address index
        (let survivors := fields.take position.val ++ fields.drop (position.val + 1)
         .ok (fields[position.val]'position.isLt)
           { state with heap := state.heap.setIfInBounds address ⟨.list survivors, false⟩ })

/-- Clip the normalized index to the two insertion boundaries. -/
inductive ListInsertPositions (length : Nat) (index : Int) : Nat → Prop where
  | front : offsetIndex length index ≤ 0 → ListInsertPositions length index 0
  | back : (length : Int) ≤ offsetIndex length index → ListInsertPositions length index length
  | inside : 0 < offsetIndex length index → offsetIndex length index < (length : Int) →
      ListInsertPositions length index (offsetIndex length index).toNat

inductive ListInsertFields (index : Int) (value : Lists.Value) :
    List Lists.Value → Except Error (List Lists.Value) → Prop where
  | inserted {fields : List Lists.Value} {position : Nat} :
      ListInsertPositions fields.length index position →
      ListInsertFields index value fields (.ok (fields.take position ++ value :: fields.drop position))

/-- Convert the index before any cell read. A reached edit checks the frozen
and active-iterator guards before computing the insertion position. -/
inductive ListInserts (state : State) (address : Address) (index value : Lists.Value) :
    Outcome Lists.Value → Prop where
  | badIndex {error : Error} : ListMethodIndices .listInsertIndexOverflow index (.error error) →
      ListInserts state address index value (.error error state)
  | edit {converted : Int} {out : Outcome Unit} :
      ListMethodIndices .listInsertIndexOverflow index (.ok converted) →
      ListEdits state address (ListInsertFields converted value) out →
      ListInserts state address index value (Outcome.resume out fun () => pure (.scalar .none))

/-- Built-in calls on expanded arguments, with independent arity, type and
store premises. Collection allocation reuses the shared heap primitives. -/
inductive Invokes (state : State) : Builtin → Actual → Outcome Lists.Value → Prop where
  | setEmpty {out : Outcome Lists.Value} : GoSet.Runtime.Allocates state none out →
      Invokes state .set ⟨[], []⟩ out
  | setOne {operand : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.Runtime.Allocates state (some operand) out → Invokes state .set ⟨[operand], []⟩ out
  | keyword {id : Builtin} {values : List Lists.Value} {name : String}
      {value : Lists.Value} {rest : List (String × Lists.Value)} :
      (∀ address, id ≠ .dictUpdate address) → (∀ template, id ≠ .stringFormat template) → id ≠ .sorted → id ≠ .dict →
      (∀ kind, id ≠ .extremum kind) → id ≠ .intConvert → id ≠ .floatConvert → id ≠ .fail →
      id ≠ .host .report → id ≠ .host .catchError → id ≠ .host .matches → id ≠ .host .freeze → id ≠ .host .makeModule →
      id ≠ .print →
      Invokes state id ⟨values, (name, value) :: rest⟩ (.error (.builtinKeyword id name) state)
  | missing {id : Builtin} : (0 < minArity id ∧ id ≠ .sorted ∧ ∀ kind, id ≠ .extremum kind) →
      Invokes state id ⟨[], []⟩ (.error (arityError id 0) state)
  | unpreparedSearch {address : Address} {kind : StringSearch} {receiver : String} {value : Lists.Value} :
      Invokes state (.boundSearch address kind receiver) ⟨[value], []⟩ (.error (.wrongCellKind address) state)
  | unaryMissing {id : Builtin} {value : Lists.Value} : 1 < minArity id →
      Invokes state id ⟨[value], []⟩ (.error (arityError id 1) state)
  | extra {id : Builtin} {first second : Lists.Value} {rest : List Lists.Value} :
      id ≠ .range → (maxArity id < (first :: second :: rest).length ∧ id ≠ .zip ∧ id ≠ .sorted ∧ id ≠ .print) →
      (∀ template, id ≠ .stringFormat template) → (∀ kind, id ≠ .extremum kind) → id ≠ .fail →
      Invokes state id ⟨first :: second :: rest, []⟩
        (.error (arityError id (first :: second :: rest).length) state)
  | rangeExtra {a b c d : Lists.Value} {rest : List Lists.Value} :
      Invokes state .range ⟨a :: b :: c :: d :: rest, []⟩
        (.error (arityError .range (a :: b :: c :: d :: rest).length) state)
  | enumerateOne {source : Lists.Value} {out : Outcome Lists.Value} :
      Enumerates state source none out → Invokes state .enumerate ⟨[source], []⟩ out
  | enumerateTwo {source start : Lists.Value} {out : Outcome Lists.Value} :
      Enumerates state source (some start) out → Invokes state .enumerate ⟨[source, start], []⟩ out
  | reversed {source : Lists.Value} {out : Outcome Lists.Value} :
      Reverses source state out → Invokes state .reversed ⟨[source], []⟩ out
  | sorted {actual : Actual} {out : Outcome Lists.Value} :
      Sorts state actual out → Invokes state .sorted actual out
  | extremum {kind : ExtremumKind} {actual : Actual} {out : Outcome Lists.Value} :
      ExtremumCalls kind actual state out → Invokes state (.extremum kind) actual out
  | intConvert {actual : Actual} {out : Outcome Lists.Value} :
      IntCalls actual state out → Invokes state .intConvert actual out
  | floatConvert {actual : Actual} {out : Outcome Lists.Value} :
      FloatCalls actual state out → Invokes state .floatConvert actual out
  | bytesConvert {actual : Actual} {out : Outcome Lists.Value} :
      BytesCalls state actual out → Invokes state .bytesConvert actual out
  | fail {actual : Actual} {out : Outcome Lists.Value} :
      FailCalls actual state out → Invokes state .fail actual out
  | catchBare {actual : Actual} :
      Invokes state (.host .catchError) actual (Catch.withoutDispatch actual state)
  | matches {actual : Actual} {out : Outcome Lists.Value} :
      Matches.Calls actual state out → Invokes state (.host .matches) actual out
  | freeze {actual : Actual} {out : Outcome Lists.Value} :
      Freeze.Calls actual state out → Invokes state (.host .freeze) actual out
  | makeModule {actual : Actual} {out : Outcome Lists.Value} :
      ModuleObject.Calls actual state out → Invokes state (.host .makeModule) actual out
  | makeObject {kind : HostObjectKind} {out : Outcome Lists.Value} :
      HostObject.Allocates kind state out → Invokes state (.host (.makeObject kind)) ⟨[], []⟩ out
  | print {actual : Actual} {out : Print.Delivery.Result} :
      Print.Delivery.Delivers actual state out → Invokes state .print actual (Print.Native.asOutcome out)
  | report {actual : Actual} {out : Outcome Lists.Value} :
      Report.Calls actual state out → Invokes state (.host .report) actual out
  | dict {actual : Actual} {out : Outcome Lists.Value} :
      ConstructsDict state actual out → Invokes state .dict actual out
  | zip {values : List Lists.Value} {out : Outcome Lists.Value} :
      Zips state values out → Invokes state .zip ⟨values, []⟩ out
  | rangeOne {stop : Lists.Value} :
      Invokes state .range ⟨[stop], []⟩
        (fromExcept (checkedRange (.scalar (.int 0)) stop (.scalar (.int 1))) state)
  | rangeTwo {start stop : Lists.Value} :
      Invokes state .range ⟨[start, stop], []⟩
        (fromExcept (checkedRange start stop (.scalar (.int 1))) state)
  | rangeThree {start stop step : Lists.Value} :
      Invokes state .range ⟨[start, stop, step], []⟩ (fromExcept (checkedRange start stop step) state)
  | emptyBool : Invokes state .bool ⟨[], []⟩ (.ok (boolValue false) state)
  | emptyList : Invokes state .list ⟨[], []⟩ (allocate [] state)
  | emptyTuple : Invokes state .tuple ⟨[], []⟩ (allocateTuple [] state)
  | bool {value : Lists.Value} :
      Invokes state .bool ⟨[value], []⟩ (Outcome.resume (truth value state) fun flag =>
        pure (boolValue flag))
  | type {value : Lists.Value} : Invokes state .type ⟨[value], []⟩ (.ok (.string (typeNameIn state.heap value)) state)
  | hash {value : Lists.Value} {out : Outcome Lists.Value} :
      Hashes state value out → Invokes state .hash ⟨[value], []⟩ out
  | ord {value : Lists.Value} {out : Outcome Lists.Value} :
      Ordinals state value out → Invokes state .ord ⟨[value], []⟩ out
  | hostFloatEq {left right : Lists.Value} {result : Except Error Lists.Value} :
      FloatEq.ChecksPair left right result →
      Invokes state (.host .floatEq) ⟨[left, right], []⟩ (fromExcept result state)
  | lenString {text : String} :
      Invokes state .len ⟨[.string text], []⟩ (.ok (countValue text.utf8ByteSize) state)
  | lenRawString {text : RawString} :
      Invokes state .len ⟨[.rawString text], []⟩ (.ok (countValue text.bytes.size) state)
  | lenBytes {payload : Array UInt8} :
      Invokes state .len ⟨[.bytes payload], []⟩ (.ok (countValue payload.size) state)
  | lenStringElems {bytes : Array UInt8} :
      Invokes state .len ⟨[.stringElems bytes], []⟩ (.ok (countValue bytes.size) state)
  | lenStringElemOrds {bytes : Array UInt8} :
      Invokes state .len ⟨[.stringElemOrds bytes], []⟩ (.ok (countValue bytes.size) state)
  | lenRange {span : RangeValue} :
      Invokes state .len ⟨[.range span], []⟩ (.ok (countValue span.length) state)
  | lenSetDisabled {address : Address} : state.setCardinality = false →
      Invokes state .len ⟨[.set address], []⟩ (.error (.builtinType .len (.set address)) state)
  | lenSet {address : Address} {observed : Except Error (List Lists.Value × Bool)} :
      state.setCardinality = true → GoSet.Runtime.Observes state.heap address observed →
      Invokes state .len ⟨[.set address], []⟩ (fromExcept (observed.map fun row => countValue row.1.length) state)
  | lenCollection {value : Lists.Value} {out : Outcome (List Lists.Value)} :
      (∀ text, value ≠ .string text) → (∀ text, value ≠ .rawString text) →
      (∀ bytes, value ≠ .stringElems bytes) → (∀ bytes, value ≠ .stringElemOrds bytes) →
      (∀ span, value ≠ .range span) → (∀ payload, value ≠ .bytes payload) →
      (∀ address, value ≠ .set address) → Items .len state value out →
      Invokes state .len ⟨[value], []⟩ (Outcome.resume out fun elements =>
        pure (countValue elements.length))
  | list {value : Lists.Value} {out : Outcome (List Lists.Value)} :
      Items .list state value out → Invokes state .list ⟨[value], []⟩ (Outcome.resume out allocate)
  | tuple {value : Lists.Value} {out : Outcome (List Lists.Value)} :
      Items .tuple state value out → Invokes state .tuple ⟨[value], []⟩ (Outcome.resume out allocateTuple)
  | absInt {value : Int} :
      Invokes state .abs ⟨[.scalar (.int value)], []⟩ (.ok (countValue value.natAbs) state)
  | absFloat {input output : UInt64} :
      Binary64.Absolute input output →
      Invokes state .abs ⟨[.scalar (.float input)], []⟩ (.ok (.scalar (.float output)) state)
  | absType {value : Lists.Value} :
      (∀ n, value ≠ .scalar (.int n)) → (∀ x, value ≠ .scalar (.float x)) →
      Invokes state .abs ⟨[value], []⟩ (.error (.builtinType .abs value) state)
  | any {value : Lists.Value} {out : Outcome Lists.Value} :
      Quantifies .any true state value out → Invokes state .any ⟨[value], []⟩ out
  | all {value : Lists.Value} {out : Outcome Lists.Value} :
      Quantifies .all false state value out → Invokes state .all ⟨[value], []⟩ out
  | listExtend {address : Address} {value : Lists.Value} {out : Outcome Lists.Value} :
      Extends state address value out → Invokes state (.listExtend address) ⟨[value], []⟩ out
  | listPopLast {address : Address} {out : Outcome Lists.Value} :
      ListPops state address none out → Invokes state (.listPop address) ⟨[], []⟩ out
  | listPopAt {address : Address} {value : Lists.Value} {out : Outcome Lists.Value} :
      ListPops state address (some value) out → Invokes state (.listPop address) ⟨[value], []⟩ out
  | listInsert {address : Address} {index value : Lists.Value} {out : Outcome Lists.Value} :
      ListInserts state address index value out → Invokes state (.listInsert address) ⟨[index, value], []⟩ out
  | listRemove {address : Address} {needle : Lists.Value} {out : Outcome Lists.Value} :
      ListRemoves state address needle out → Invokes state (.listRemove address) ⟨[needle], []⟩ out
  | listIndex {address : Address} {needle : Lists.Value} {out : Outcome Lists.Value} :
      ListIndexes state address needle none none out → Invokes state (.listIndex address) ⟨[needle], []⟩ out
  | listIndexFrom {address : Address} {needle start : Lists.Value} {out : Outcome Lists.Value} :
      ListIndexes state address needle (some start) none out →
      Invokes state (.listIndex address) ⟨[needle, start], []⟩ out
  | listIndexBetween {address : Address} {needle start stop : Lists.Value} {out : Outcome Lists.Value} :
      ListIndexes state address needle (some start) (some stop) out →
      Invokes state (.listIndex address) ⟨[needle, start, stop], []⟩ out
  | stringAffix {kind : StringAffix} {receiver : String} {pattern : Lists.Value} {out : Outcome Lists.Value} :
      StringAffixes state kind receiver pattern none none out →
      Invokes state (.stringAffix kind receiver) ⟨[pattern], []⟩ out
  | stringAffixFrom {kind : StringAffix} {receiver : String} {pattern start : Lists.Value}
      {out : Outcome Lists.Value} :
      StringAffixes state kind receiver pattern (some start) none out →
      Invokes state (.stringAffix kind receiver) ⟨[pattern, start], []⟩ out
  | stringAffixBetween {kind : StringAffix} {receiver : String} {pattern start stop : Lists.Value}
      {out : Outcome Lists.Value} :
      StringAffixes state kind receiver pattern (some start) (some stop) out →
      Invokes state (.stringAffix kind receiver) ⟨[pattern, start, stop], []⟩ out
  | stringSearch {kind : StringSearch} {receiver : String} {needle : Lists.Value} {out : Outcome Lists.Value} :
      StringSearches state kind receiver needle none none out →
      Invokes state (.stringSearch kind receiver) ⟨[needle], []⟩ out
  | stringSearchFrom {kind : StringSearch} {receiver : String} {needle start : Lists.Value}
      {out : Outcome Lists.Value} :
      StringSearches state kind receiver needle (some start) none out →
      Invokes state (.stringSearch kind receiver) ⟨[needle, start], []⟩ out
  | stringSearchBetween {kind : StringSearch} {receiver : String} {needle start stop : Lists.Value}
      {out : Outcome Lists.Value} :
      StringSearches state kind receiver needle (some start) (some stop) out →
      Invokes state (.stringSearch kind receiver) ⟨[needle, start, stop], []⟩ out
  | stringPartition {kind : StringPartition} {receiver : String} {separator : Lists.Value}
      {out : Outcome Lists.Value} :
      StringPartitions state kind receiver separator out →
      Invokes state (.stringPartition kind receiver) ⟨[separator], []⟩ out
  | stringRemoveAffix {kind : StringAffix} {receiver : String} {affix : Lists.Value}
      {out : Outcome Lists.Value} :
      StringAffixRemovals state kind receiver affix out →
      Invokes state (.stringRemoveAffix kind receiver) ⟨[affix], []⟩ out
  | stringReplace {receiver : String} {old new : Lists.Value} {out : Outcome Lists.Value} :
      StringReplaces state receiver old new none out →
      Invokes state (.stringReplace receiver) ⟨[old, new], []⟩ out
  | stringReplaceLimited {receiver : String} {old new count : Lists.Value} {out : Outcome Lists.Value} :
      StringReplaces state receiver old new (some count) out →
      Invokes state (.stringReplace receiver) ⟨[old, new, count], []⟩ out
  | stringSplitDefault {kind : StringSplit} {receiver : String} {out : Outcome Lists.Value} :
      StringSplits state kind receiver none none out → Invokes state (.stringSplit kind receiver) ⟨[], []⟩ out
  | stringSplitSeparator {kind : StringSplit} {receiver : String} {sep : Lists.Value} {out : Outcome Lists.Value} :
      StringSplits state kind receiver (some sep) none out → Invokes state (.stringSplit kind receiver) ⟨[sep], []⟩ out
  | stringSplitLimited {kind : StringSplit} {receiver : String} {sep count : Lists.Value} {out : Outcome Lists.Value} :
      StringSplits state kind receiver (some sep) (some count) out →
      Invokes state (.stringSplit kind receiver) ⟨[sep, count], []⟩ out
  | stringRender {kind : StringRender} {value : Lists.Value} {out : Except Error Lists.Value} :
      CallStringRenders state.heap kind value out →
      Invokes state (.stringRender kind) ⟨[value], []⟩ (fromExcept out state)
  | stringJoin {receiver : Array UInt8} {source : Lists.Value} {out : Outcome Lists.Value} :
      StringJoins state receiver source out → Invokes state (.stringJoin receiver) ⟨[source], []⟩ out
  | bytesElems {payload : Array UInt8} :
      Invokes state (.bytesElems payload) ⟨[], []⟩ (.ok (.bytesElems payload) state)
  | stringElems {bytes : Array UInt8} :
      Invokes state (.stringElems bytes) ⟨[], []⟩ (.ok (.stringElems bytes) state)
  | stringElemOrds {bytes : Array UInt8} :
      Invokes state (.stringElemOrds bytes) ⟨[], []⟩ (.ok (.stringElemOrds bytes) state)
  | stringCodepoints {ordinal bytes} :
      Invokes state (.stringCodepoints ordinal bytes) ⟨[], []⟩ (.ok (.stringCodepoints ordinal bytes) state)
  | stringIsSpace {receiver : String} {out : Outcome Lists.Value} :
      StringSpaceTests state receiver out → Invokes state (.stringIsSpace receiver) ⟨[], []⟩ out
  | stringCharacter {kind : StringCharacterClass} {receiver : String} {out : Outcome Lists.Value} :
      StringCharacterTests kind state receiver out → Invokes state (.stringCharacter kind receiver) ⟨[], []⟩ out
  | stringCase {kind : StringCasePredicate} {receiver : String} {out : Outcome Lists.Value} :
      StringCaseTests state receiver kind out → Invokes state (.stringCase kind receiver) ⟨[], []⟩ out
  | stringCaseConversion {kind : StringCaseConversion} {receiver : String} {out : Outcome Lists.Value} :
      StringCaseConversions state kind receiver out →
      Invokes state (.stringCaseConversion kind receiver) ⟨[], []⟩ out
  | stringSplitLinesDefault {receiver : String} {out : Outcome Lists.Value} :
      StringSplitLines state receiver none out → Invokes state (.stringSplitLines receiver) ⟨[], []⟩ out
  | stringSplitLinesKeepEnds {receiver : String} {keepEnds : Lists.Value} {out : Outcome Lists.Value} :
      StringSplitLines state receiver (some keepEnds) out →
      Invokes state (.stringSplitLines receiver) ⟨[keepEnds], []⟩ out
  | stringStripDefault {kind : StringStrip} {receiver : String} {out : Outcome Lists.Value} :
      StringStrips state kind receiver none out → Invokes state (.stringStrip kind receiver) ⟨[], []⟩ out
  | stringStripCutset {kind : StringStrip} {receiver : String} {cutset : Lists.Value} {out : Outcome Lists.Value} :
      StringStrips state kind receiver (some cutset) out →
      Invokes state (.stringStrip kind receiver) ⟨[cutset], []⟩ out
  | listClear {address : Address} {out : Outcome Unit} :
      ListEdits state address (fun _ replacement => replacement = .ok []) out →
      Invokes state (.listClear address) ⟨[], []⟩ (Outcome.resume out fun () => pure (.scalar .none))
  | dictGet {address : Address} {key : Lists.Value} {out : Outcome Lists.Value} :
      DictGets state address key (.scalar .none) out → Invokes state (.dictGet address) ⟨[key], []⟩ out
  | dictGetDefault {address : Address} {key fallback : Lists.Value} {out : Outcome Lists.Value} :
      DictGets state address key fallback out → Invokes state (.dictGet address) ⟨[key, fallback], []⟩ out
  | dictPop {address : Address} {key : Lists.Value} {out : Outcome Lists.Value} :
      DictPops state address key none out → Invokes state (.dictPop address) ⟨[key], []⟩ out
  | dictPopDefault {address : Address} {key fallback : Lists.Value} {out : Outcome Lists.Value} :
      DictPops state address key (some fallback) out → Invokes state (.dictPop address) ⟨[key, fallback], []⟩ out
  | dictSetDefault {address : Address} {key : Lists.Value} {out : Outcome Lists.Value} :
      DictSetDefaults state address key (.scalar .none) out → Invokes state (.dictSetDefault address) ⟨[key], []⟩ out
  | dictSetDefaultValue {address : Address} {key fallback : Lists.Value} {out : Outcome Lists.Value} :
      DictSetDefaults state address key fallback out → Invokes state (.dictSetDefault address) ⟨[key, fallback], []⟩ out
  | dictPopItem {address : Address} {out : Outcome Lists.Value} :
      DictPopItems state address out → Invokes state (.dictPopItem address) ⟨[], []⟩ out
  | dictUpdate {address : Address} {actual : Actual} {out : Outcome Lists.Value} :
      DictUpdates address state actual out → Invokes state (.dictUpdate address) actual out
  | stringFormat {template : Array UInt8} {actual : Actual} {out : Except Error Lists.Value} :
      Formats state.heap template actual out → Invokes state (.stringFormat template) actual (fromExcept out state)
  | dictClear {address : Address} {out : Outcome Unit} :
      DictClears state address out →
      Invokes state (.dictClear address) ⟨[], []⟩ (Outcome.resume out fun () => pure (.scalar .none))
  | dictSnapshot {address : Address} {kind : DictSnapshot} {out : Outcome Lists.Value} :
      Snapshots state address kind out → Invokes state (.dictSnapshot kind address) ⟨[], []⟩ out
  | unaryExtra {id : Builtin} {value : Lists.Value} : maxArity id = 0 →
      Invokes state id ⟨[value], []⟩ (.error (arityError id 1) state)
  | setAdd {address : Address} {key : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.Adds state address key out → Invokes state (.setAdd address) ⟨[key], []⟩ out
  | setDiscard {address : Address} {key : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.Discards state address key out → Invokes state (.setDiscard address) ⟨[key], []⟩ out
  | setClear {address : Address} {out : Outcome Lists.Value} :
      GoSet.Clears state address out → Invokes state (.setClear address) ⟨[], []⟩ out
  | setSymmetricDifference {address : Address} {operand : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.SymmetricDifferences state address operand out → Invokes state (.setSymmetricDifference address) ⟨[operand], []⟩ out
  | setSuperset {address : Address} {operand : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.SupersetRuns state address operand out → Invokes state (.setSuperset address) ⟨[operand], []⟩ out
  | setSubset {address : Address} {operand : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.SubsetRuns state address operand out → Invokes state (.setSubset address) ⟨[operand], []⟩ out
  | setUpdateZero {address : Address} {out : Outcome Lists.Value} :
      GoSet.Updates state address none out → Invokes state (.setUpdate address) ⟨[], []⟩ out
  | setUpdateOne {address : Address} {operand : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.Updates state address (some operand) out → Invokes state (.setUpdate address) ⟨[operand], []⟩ out
  | setDifference {address : Address} {operand : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.Differences state address operand out → Invokes state (.setDifference address) ⟨[operand], []⟩ out
  | setIntersection {address : Address} {operand : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.Intersections state address operand out → Invokes state (.setIntersection address) ⟨[operand], []⟩ out
  | setUnionZero {address : Address} {out : Outcome Lists.Value} :
      GoSet.Unions state address none out → Invokes state (.setUnion address) ⟨[], []⟩ out
  | setUnionOne {address : Address} {operand : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.Unions state address (some operand) out → Invokes state (.setUnion address) ⟨[operand], []⟩ out
  | setPop {address : Address} {out : Outcome Lists.Value} :
      GoSet.Pops state address out → Invokes state (.setPop address) ⟨[], []⟩ out
  | setRemove {address : Address} {key : Lists.Value} {out : Outcome Lists.Value} :
      GoSet.Removes state address key out → Invokes state (.setRemove address) ⟨[key], []⟩ out
  | listAppend {address : Address} {value : Lists.Value} {out : Outcome Lists.Value} :
      Appends state address value out → Invokes state (.listAppend address) ⟨[value], []⟩ (appendMethodResult out)

end Silmaril.Languages.Starlark.Functions.Builtins
