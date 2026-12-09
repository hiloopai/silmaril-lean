module

public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Eval
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Cleanup
import Silmaril.Proofs.Languages.Starlark.Lists.Iteration.Truth

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- Iterator acquisition reads the reached heap but enters no guard.
Even an acquisition fault leaves the entire state unchanged. -/
theorem acquireIterator_finishState (source : Value) (state : State) :
    finishState (acquireIterator source state) = state :=
  Proofs.Languages.Starlark.Lists.Iteration.acquireIterator_finishState source state

theorem projectCell_finishState {α : Type} (address : Address) (project : Contents → Option α)
    (state : State) : finishState (projectCell address project state) = state :=
  Proofs.Languages.Starlark.Lists.Iteration.projectCell_finishState address project state

theorem map_finishState {α β : Type} (action : Meaning α) (f : α → β) (state : State) :
    finishState ((f <$> action) state) = finishState (action state) :=
  Proofs.Languages.Starlark.Lists.Iteration.map_finishState action f state

/-- Truth testing reads the store and preserves it on success and failure. -/
theorem truth_finishState (value : Value) (state : State) :
    finishState (truth value state) = state :=
  Proofs.Languages.Starlark.Lists.Iteration.truth_finishState value state

/-- Exact reached Boolean and state for binary truth, without an iterator. -/
theorem bytesTruth_iff (state : State) (payload : Array UInt8) (out : Outcome Bool) :
    BytesTruth state payload out ↔ truth (.bytes payload) state = out :=
  Proofs.Languages.Starlark.Lists.Iteration.bytesTruth_iff state payload out

/-- The constant-time exhaustion test agrees with absence of a next yield. -/
theorem cursor_exhausted_iff (cursor : Cursor) : cursor.exhausted = true ↔ cursor.advance = none :=
  Proofs.Languages.Starlark.Lists.Iteration.cursor_exhausted_iff cursor

/-- Exact agreement between cursor yield rules and materialization. -/
theorem cursorCollects_iff_collect (cursor : Cursor) (values : List Value) :
    CursorCollects cursor values ↔ cursor.collect = values :=
  Proofs.Languages.Starlark.Lists.Iteration.cursorCollects_iff_collect cursor values

/-- The remaining count is the number of yielded values. -/
theorem cursorCollects_length {cursor : Cursor} {values : List Value}
    (ran : CursorCollects cursor values) : values.length = cursor.remaining :=
  Proofs.Languages.Starlark.Lists.Iteration.cursorCollects_length ran

/-- The source cursor either fails on its reached read or yields all fields
in order for one edit. -/
theorem extendsFields_iff_extension (state : State) (source : Value) (fields : List Value)
    (out : Except Error (List Value)) : ExtendsFields state source fields out ↔ extension state source fields = out :=
  Proofs.Languages.Starlark.Lists.Iteration.extendsFields_iff_extension state source fields out

/-- Both list reads precede the edit. This also covers two aliases of the
same list, even when its children contain shared addresses. -/
theorem extendList_of_list {state : State} {address source : Address} {fields lhs : List Value}
    {frozen : Bool} (left : state.heap[address]? = some ⟨.list lhs, false⟩)
    (right : state.heap[source]? = some ⟨.list fields, frozen⟩) (idle : address ∉ state.iterators) :
    extendList address (.list source) state = .ok ()
      { state with heap := state.heap.setIfInBounds address ⟨.list (lhs ++ fields), false⟩ } :=
  Proofs.Languages.Starlark.Lists.Iteration.extendList_of_list left right idle

theorem extendList_self {state : State} {address : Address} {fields : List Value}
    (found : state.heap[address]? = some ⟨.list fields, false⟩) (idle : address ∉ state.iterators) :
    extendList address (.list address) state = .ok ()
      { state with heap := state.heap.setIfInBounds address ⟨.list (fields ++ fields), false⟩ } :=
  extendList_of_list found found idle

/-- Node unpacking agrees with its checked cursor denotation. -/
theorem unpacksValue_iff_unpackValue (state : State) (value : Value) (arity : Nat)
    (out : Outcome (List Value)) : UnpacksValue state value arity out ↔
      unpackValue arity value state = out :=
  ⟨Proofs.Languages.Starlark.Lists.Iteration.unpackValue_eq_of_unpacks,
    fun ran => ran ▸ Proofs.Languages.Starlark.Lists.Iteration.unpacksValue_unpackValue state value arity⟩

/-- A successful node unpack supplies exactly one value per child. -/
theorem unpacksValue_length {s t : State} {value : Value} {arity : Nat} {values : List Value}
    (ran : UnpacksValue s value arity (.ok values t)) : values.length = arity := by
  cases ran with
  | items _ size yields => exact (cursorCollects_length yields).trans size

/-- The target rules determine the exact writes or error and final state. -/
theorem bindsTarget_iff_bindTarget (state : State) (value : Value) (target : LoopTarget)
    (out : Outcome Unit) : BindsTarget state value target out ↔ bindTarget target value state = out :=
  ⟨Proofs.Languages.Starlark.Lists.Iteration.bindTarget_eq_of_binds,
    fun same => same ▸ Proofs.Languages.Starlark.Lists.Iteration.bindsTarget_bindTarget state value target⟩

/-- An error checking a node's item preserves that node's incoming state. -/
theorem unpackValue_failure_state {s final : State} {value : Value} {arity : Nat}
    {error : Error} (ran : UnpacksValue s value arity (.error error final)) : final = s :=
  Proofs.Languages.Starlark.Lists.Iteration.unpackValue_failure_state ran

/-- A flat pattern still preserves its complete incoming state on failure. -/
theorem bindsTarget_failure_state {s final : State} {value : Value} {bindings : List Binding}
    {error : Error} (ran : BindsTarget s value (.unpack bindings) (.error error final)) : final = s :=
  Proofs.Languages.Starlark.Lists.Iteration.bindsTarget_failure_state ran

/-- Cursor stepping agrees with iteration denotation when body outcomes agree. -/
theorem cursor_eq_of_runs {body : State → Outcome Flow → Prop} {meaning : Meaning Flow}
    {target : LoopTarget} {cursor : SequentialCursor} {state : State} {out : Outcome Flow}
    (bodyEq : ∀ s result, body s result → meaning s = result)
    (ran : CursorRuns body target cursor state out) :
    denoteCursor target meaning cursor state = out :=
  Proofs.Languages.Starlark.Lists.Iteration.cursor_eq_of_runs bodyEq ran

/-- Cursor iteration has a derivation given a derivation for each body outcome. -/
theorem cursor_runs_denote (body : State → Outcome Flow → Prop) (meaning : Meaning Flow)
    (bodyRuns : ∀ s, body s (meaning s)) (target : LoopTarget) (cursor : SequentialCursor) (state : State) :
    CursorRuns body target cursor state (denoteCursor target meaning cursor state) :=
  Proofs.Languages.Starlark.Lists.Iteration.cursor_runs_denote body meaning bodyRuns target cursor state

/-- The suite denotation agrees with the independent rules on exact outcomes. -/
theorem runs_iff_denoteSuite {depth : Nat} (code : Suite depth) (state : State)
    (out : Outcome Flow) : Runs state (.suite code) out ↔ denoteSuite code state = out :=
  ⟨Proofs.Languages.Starlark.Lists.Iteration.denoteSuite_eq_of_runs,
    fun h => h ▸ Proofs.Languages.Starlark.Lists.Iteration.runs_denoteSuite code state⟩

/-- Every suite exit restores the incoming active iterators, including dynamic errors. -/
theorem iterators_denoteSuite {depth : Nat} (code : Suite depth) (state : State) :
    (finishState (denoteSuite code state)).iterators = state.iterators :=
  Proofs.Languages.Starlark.Lists.Iteration.iterators_denoteSuite code state

/-- A loop keeps the iterator stack left by its operand, including on abrupt exits. -/
theorem iterators_denoteForIn (target : LoopTarget) (body : Meaning Flow) (operand : Outcome Value) :
    (finishState (denoteForIn target body operand)).iterators = (finishState operand).iterators :=
  Proofs.Languages.Starlark.Lists.Iteration.iterators_denoteForIn target body operand

/-- The mutable-cell guard rejects edits through any alias of an actively iterated cell. -/
theorem editCell_iterating (state : State) (address : Address)
    (edit : Contents → Except Error Contents) {cell : Cell}
    (found : state.heap[address]? = some cell) (mutable : cell.frozen = false)
    (active : address ∈ state.iterators) :
    editCell address edit state = .error (.activeIteration address) state :=
  Proofs.Languages.Starlark.Lists.Iteration.editCell_iterating state address edit found mutable active

/-- An element view starts at offset zero without a heap guard. The loop
judgment and denotation agree on the full outcome after iterator restoration. -/
theorem stringElemsForIn_iff (target : LoopTarget) (bytes : Array UInt8) (state : State)
    (body : Meaning Flow) (runs : State → Outcome Flow → Prop)
    (agrees : ∀ s result, runs s result ↔ body s = result) (out : Outcome Flow) :
    (∃ result, CursorRuns runs target (.counted (.stringElems bytes 0)) state result ∧
      restoreIterators state.iterators result = out) ↔
      denoteForIn target body (.ok (.stringElems bytes) state) = out :=
  Proofs.Languages.Starlark.Lists.Iteration.stringElemsForIn_iff target bytes state body runs agrees out

/-- Each acquisition of an immutable view starts at zero with no guard,
no decode, and no change to the reached state. -/
theorem acquireForIn_codepoints (ordinal : Bool) (bytes : Array UInt8) (state : State) :
    acquireForIn (.stringCodepoints ordinal bytes) state = .ok (none, .runes ordinal ⟨⟨bytes⟩, 0⟩) state := rfl

/-- A rune loop agrees with the independent step and binding rules,
including early exits and restoration of the exact incoming stack. -/
theorem codepointForIn_iff (target : LoopTarget) (ordinal : Bool) (bytes : Array UInt8) (state : State)
    (body : Meaning Flow) (runs : State → Outcome Flow → Prop)
    (agrees : ∀ s result, runs s result ↔ body s = result) (out : Outcome Flow) :
    (∃ result, CursorRuns runs target (.runes ordinal ⟨⟨bytes⟩, 0⟩) state result ∧
      restoreIterators state.iterators result = out) ↔
      denoteForIn target body (.ok (.stringCodepoints ordinal bytes) state) = out :=
  Proofs.Languages.Starlark.Lists.Iteration.codepointForIn_iff target ordinal bytes state body runs agrees out

/-- Setup is a typed bounded read with an exact cursor or error and no edit. -/
theorem acquiresSet_iff (state : State) (address : Address) (out : Outcome (Option Address × Cursor)) :
    AcquiresSet state address out ↔ acquireCountedForIn (.set address) state = out :=
  Proofs.Languages.Starlark.Lists.Iteration.acquiresSet_iff state address out

/-- Match the exact result or fault and complete reached state of a set loop
when its operand has successfully evaluated. -/
theorem setForRuns_iff (target : LoopTarget) (address : Address) (state : State)
    (body : Meaning Flow) (runs : State → Outcome Flow → Prop)
    (agrees : ∀ s result, runs s result ↔ body s = result) (out : Outcome Flow) :
    SetForRuns runs target state address out ↔ denoteForIn target body (.ok (.set address) state) = out :=
  Proofs.Languages.Starlark.Lists.Iteration.setForRuns_iff target address state body runs agrees out

end Silmaril.Languages.Starlark.Lists.Iteration
