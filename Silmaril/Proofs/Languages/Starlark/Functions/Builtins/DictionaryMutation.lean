module

public import Silmaril.Languages.Starlark.Functions.Builtins.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Comparison.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem erases_eq {code : Key} {rows survivors : List Entry} {found : Option Entry}
    (ran : ErasesEntry code rows found survivors) :
    findEntry code rows = found ∧ eraseEntry code rows = survivors := by
  induction ran <;> simp_all [findEntry, eraseEntry, beq_iff_eq]

private theorem erases_total (code : Key) (rows : List Entry) :
    ErasesEntry code rows (findEntry code rows) (eraseEntry code rows) := by
  induction rows with
  | nil => exact .empty
  | cons row rows ih =>
    by_cases same : row.keyCode = code
    · simpa [findEntry, eraseEntry, beq_iff_eq, same] using ErasesEntry.reached (rest := rows) same
    · simpa [findEntry, eraseEntry, beq_iff_eq, same] using ErasesEntry.kept same ih

theorem erasesEntry_iff (code : Key) (rows : List Entry) (found : Option Entry) (survivors : List Entry) :
    ErasesEntry code rows found survivors ↔
      findEntry code rows = found ∧ eraseEntry code rows = survivors :=
  ⟨erases_eq, fun ⟨selected, remaining⟩ => remaining ▸ selected ▸ erases_total code rows⟩

private theorem keyOf_heap (state : State) (key : Value) :
    ({ heap := state.heap } : State).keyOf key = state.keyOf key := by
  cases key <;> rfl

private theorem lookup_of_rows {state : State} {address : Address} {rows : List Entry}
    {frozen : Bool} {key : Value} {code : Key}
    (read : state.heap[address]? = some ⟨.dict rows, frozen⟩) (encoded : state.keyOf key = .ok code) :
    Comparison.lookupDictionary state.heap address key = .ok (findEntry code rows) := by
  simp [Comparison.lookupDictionary, Comparison.dictionaryEntries, read, keyOf_heap, encoded,
    bind, Except.bind, pure, Except.pure]

private theorem pop_after_erase {state : State} {address : Address} {rows survivors : List Entry}
    {key : Value} {code : Key} {found : Option Entry} (fallback : Option Value)
    (read : state.heap[address]? = some ⟨.dict rows, false⟩) (idle : address ∉ state.iterators)
    (encoded : state.keyOf key = .ok code) (erased : ErasesEntry code rows found survivors) :
    popAt address key fallback state =
      match found with
      | some entry => .ok entry.value
        { state with heap := state.heap.setIfInBounds address ⟨.dict survivors, false⟩ }
      | none =>
        match fallback with
        | some value => .ok value state
        | none => .error (.missingKey key) state := by
  have ⟨selected, remaining⟩ := erases_eq erased
  simp [popAt, eraseDict, editCell, getCell, read, idle, encoded, remaining, lookup_of_rows read encoded,
    selected, bind, EStateM.bind, Except.bind, pure, Except.pure, Outcome.resume, Contents.sameMutableKind]
  cases found <;> rfl

private theorem pop_eq_of_pops {state : State} {address : Address} {key : Value}
    {fallback : Option Value} {out : Outcome Value} (ran : DictPops state address key fallback out) :
    popAt address key fallback state = out := by
  cases ran with
  | dangling found => simp [popAt, eraseDict, editCell, getCell, found, bind, EStateM.bind, Outcome.resume]
  | frozen found => simp [popAt, eraseDict, editCell, getCell, found, bind, EStateM.bind, Outcome.resume]
  | active found active => simp [popAt, eraseDict, editCell, getCell, found, active, bind, EStateM.bind, Outcome.resume]
  | @wrongKind contents found idle wrong =>
    cases contents <;> first
    | exact (wrong _ rfl).elim
    | simp [popAt, eraseDict, editCell, getCell, found, idle, bind, EStateM.bind, Outcome.resume]
  | keyError found idle encoded =>
    simp [popAt, eraseDict, editCell, getCell, found, idle, encoded, bind, EStateM.bind, Except.bind, Outcome.resume]
  | hit found idle encoded erased | miss found idle encoded erased =>
    exact pop_after_erase fallback found idle encoded erased

theorem dictPops_iff_popAt (state : State) (address : Address) (key : Value) (fallback : Option Value)
    (out : Outcome Value) : DictPops state address key fallback out ↔ popAt address key fallback state = out := by
  refine ⟨pop_eq_of_pops, fun eq => ?_⟩
  rw [← eq]
  have exactPop (result : Outcome Value) (ran : DictPops state address key fallback result) :=
    pop_eq_of_pops ran ▸ ran
  cases found : state.heap[address]? with
  | none => exact exactPop _ (.dangling found)
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases frozen with
    | true => exact exactPop _ (.frozen found)
    | false =>
      by_cases active : address ∈ state.iterators
      · exact exactPop _ (.active found active)
      · cases contents with
        | dict rows =>
          cases encoded : state.keyOf key with
          | error => exact exactPop _ (.keyError found active encoded)
          | ok code =>
            have erased := erases_total code rows
            cases lookup : findEntry code rows with
            | none => exact exactPop _ (.miss found active encoded (lookup ▸ erased))
            | some => exact exactPop _ (.hit found active encoded (lookup ▸ erased))
        | _ => exact exactPop _ (.wrongKind found active (by intro _ equal; cases equal))

private theorem append_on_miss (entry : Entry) (rows : List Entry)
    (miss : findEntry entry.keyCode rows = none) : putEntry entry rows = rows ++ [entry] := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases same : row.keyCode = entry.keyCode
    · simp [findEntry, same] at miss
    · simp [putEntry, beq_iff_eq, same, ih (by simpa [findEntry, beq_iff_eq, same] using miss)]

private theorem setDefault_eq {state : State} {address : Address} {key fallback : Value}
    {out : Outcome Value} (ran : DictSetDefaults state address key fallback out) :
    setDefaultAt address key fallback state = out := by
  have lookup := Comparison.dictionaryLookup_iff state.heap address key
  cases ran with
  | readError read | hit read => simp [setDefaultAt, (lookup _).mp read]
  | frozenMiss read found =>
    simp [setDefaultAt, (lookup _).mp read, writeDict, editCell, getCell, found, bind, EStateM.bind]
  | activeMiss read found active =>
    simp [setDefaultAt, (lookup _).mp read, writeDict, editCell, getCell, found, active,
      bind, EStateM.bind]
  | @inserted rows code found idle encoded miss =>
    have missing := (Comparison.looksUp_iff_findEntry ..).mp miss
    have read := (lookup_of_rows found encoded).trans (congrArg Except.ok missing)
    simp [setDefaultAt, read, writeDict, editCell, getCell, found, idle, encoded,
      append_on_miss ⟨key, code, fallback⟩ rows missing,
      bind, EStateM.bind, Except.bind, pure, Except.pure, Contents.sameMutableKind]
    rfl

private theorem rows_of_read {heap : Heap} {address : Address} {rows : List Entry}
    (read : Comparison.dictionaryEntries heap address = .ok rows) :
    ∃ frozen, heap[address]? = some ⟨.dict rows, frozen⟩ := by
  cases found : heap[address]? with
  | none => simp [Comparison.dictionaryEntries, found] at read
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases contents <;> simp_all [Comparison.dictionaryEntries]

theorem dictSetDefaults_iff_setDefaultAt (state : State) (address : Address) (key fallback : Value)
    (out : Outcome Value) : DictSetDefaults state address key fallback out ↔ setDefaultAt address key fallback state = out := by
  refine ⟨setDefault_eq, fun equal => ?_⟩
  rw [← equal]
  have exactSet (result : Outcome Value) (ran : DictSetDefaults state address key fallback result) :=
    setDefault_eq ran ▸ ran
  have lookup := Comparison.dictionaryLookup_iff state.heap address key
  cases read : Comparison.lookupDictionary state.heap address key with
  | error => exact exactSet _ (.readError ((lookup _).mpr read))
  | ok result =>
    cases result with
    | some => exact exactSet _ (.hit ((lookup _).mpr read))
    | none =>
      have miss := (lookup _).mpr read
      cases miss with
      | searched stored encoded noneFound =>
        obtain ⟨frozen, found⟩ := rows_of_read stored
        have miss := Comparison.DictionaryLookup.searched stored encoded noneFound
        cases frozen with
        | true => exact exactSet _ (.frozenMiss miss found)
        | false =>
          by_cases active : address ∈ state.iterators
          · exact exactSet _ (.activeMiss miss found active)
          · exact exactSet _ (.inserted found active ((keyOf_heap state key).symm ▸ encoded) noneFound)

private theorem popItem_eq {state : State} {address : Address} {out : Outcome Value}
    (ran : DictPopItems state address out) : popItemAt address state = out := by
  cases ran with
  | dangling read => simp [popItemAt, Comparison.dictionaryEntries, read]
  | @wrongKind cell read wrong =>
    obtain ⟨contents, frozen⟩ := cell
    cases contents <;> first
    | exact (wrong _ rfl).elim
    | simp [popItemAt, Comparison.dictionaryEntries, read]
  | empty read => simp [popItemAt, Comparison.dictionaryEntries, read]
  | frozen read =>
    simp [popItemAt, Comparison.dictionaryEntries, editCell, getCell, read, bind, EStateM.bind]
  | active read active =>
    simp [popItemAt, Comparison.dictionaryEntries, editCell, getCell, read, active, bind, EStateM.bind]
  | removed read idle =>
    simp [popItemAt, Comparison.dictionaryEntries, editCell, getCell, read, idle, bind, EStateM.bind,
      Contents.sameMutableKind]

theorem dictPopItems_iff_popItemAt (state : State) (address : Address) (out : Outcome Value) :
    DictPopItems state address out ↔ popItemAt address state = out := by
  refine ⟨popItem_eq, fun equal => ?_⟩
  rw [← equal]
  have exactItem (result : Outcome Value) (ran : DictPopItems state address result) := popItem_eq ran ▸ ran
  cases read : state.heap[address]? with
  | none => exact exactItem _ (.dangling read)
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases contents with
    | dict rows =>
      cases rows with
      | nil => exact exactItem _ (.empty read)
      | cons row rows =>
        cases frozen with
        | true => exact exactItem _ (.frozen read)
        | false =>
          by_cases active : address ∈ state.iterators
          · exact exactItem _ (.active read active)
          · exact exactItem _ (.removed read active)
    | _ => exact exactItem _ (.wrongKind read (by intro _ equal; cases equal))

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
