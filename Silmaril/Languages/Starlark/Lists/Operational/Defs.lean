module

public import Silmaril.Languages.Starlark.Lists.Defs
public import Silmaril.Languages.Starlark.Lists.Comparison.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.PercentFormat.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists

/-- Shared checked interpretation of one optional window bound. -/
inductive WindowBounds (typeError : Value → Error) (overflow : Int → Error) (length default : Nat) :
    Option Value → Except Error Nat → Prop where
  | omitted : WindowBounds typeError overflow length default none (.ok default)
  | noneValue : WindowBounds typeError overflow length default (some (.scalar .none)) (.ok default)
  | invalid {value : Value} : value ≠ .scalar .none → (∀ n, value ≠ .scalar (.int n)) →
      WindowBounds typeError overflow length default (some value) (.error (typeError value))
  | overflow {index : Int} : ¬ (-2147483648 ≤ index ∧ index ≤ 2147483647) →
      WindowBounds typeError overflow length default (some (.scalar (.int index))) (.error (overflow index))
  | valid {index : Int} : -2147483648 ≤ index ∧ index ≤ 2147483647 →
      WindowBounds typeError overflow length default (some (.scalar (.int index)))
        (.ok (min length (offsetIndex length index).toNat))

/-- Selection reads an attribute object's field or binds an ordinary receiver method. -/
inductive Attribute.Selects (state : State) : Attribute → List Value → Outcome Value → Prop where
  | bound {selector : Attribute} {receiver : Value} {method : Builtin} :
      receiver.moduleAddress? = none → selector.bind receiver = some method →
      Attribute.searchSelection state.boundSearchIdentity receiver method = none →
      Selects state selector [receiver] (.ok (.builtin method) state)
  | freshSearch {selector : Attribute} {receiver : Value} {method : Builtin} {kind : StringSearch} {text : String} :
      receiver.moduleAddress? = none → selector.bind receiver = some method →
      Attribute.searchSelection state.boundSearchIdentity receiver method = some (kind, text) →
      Selects state selector [receiver] (.ok (.builtin (.boundSearch state.heap.size kind text))
        {state with heap := state.heap.push ⟨.boundSearch kind text, true⟩})
  | missing {selector : Attribute} {receiver : Value} :
      receiver.moduleAddress? = none → selector.bind receiver = none →
      Selects state selector [receiver] (.error (.missingAttribute receiver selector.name) state)
  | objectField {selector : Attribute} {address : Address} {result : Except Error Value} :
      state.heap.objectAttr address selector.name = result →
      Selects state selector [.moduleObj address] (fromExcept result state)
  | malformed {selector : Attribute} {values : List Value} :
      (∀ value, values ≠ [value]) →
      Selects state selector values (.error .attributeOperands state)

/-- Evaluate a reached operator or propagate an operand failure. The scalar
and sequence cases retain their existing checked operation. -/
inductive ScalarOp.Runs : ScalarOp → Outcome (List Value) → Outcome Value → Prop where
  | operandError {op : ScalarOp} {state : State} {error : Error} :
      Runs op (.error error state) (.error error state)
  | unary (op : UnaryOp) (state : State) (args : List Value) :
      Runs (.unary op) (.ok args state) ((ScalarOp.unary op).apply args state)
  | binary (op : BinaryOp) (state : State) (args : List Value) :
      percentOperands op args = none → setMinusOperands op args = none →
      setPipeOperands op args = none → setAmpOperands op args = none → setXorOperands op args = none →
      Runs (.binary op) (.ok args state) ((ScalarOp.binary op).apply args state)
  | setMinus {state : State} {left right : Address} {out : Outcome Value} :
      GoSet.Differences state left (.set right) out → Runs (.binary .sub) (.ok [.set left, .set right] state) out
  | setPipe {state : State} {left right : Address} {out : Outcome Value} :
      GoSet.Unions state left (some (.set right)) out → Runs (.binary .bitOr) (.ok [.set left, .set right] state) out
  | setAmp {state : State} {left right : Address} {out : Outcome Value} :
      GoSet.Intersections state left (.set right) out → Runs (.binary .bitAnd) (.ok [.set left, .set right] state) out
  | setXor {state : State} {left right : Address} {out : Outcome Value} :
      GoSet.SymmetricDifferences state left (.set right) out → Runs (.binary .bitXor) (.ok [.set left, .set right] state) out
  | percent {op : BinaryOp} {state : State} {args : List Value} {template : Array UInt8}
      {rhs : Value} {out : Except Error Value} :
      percentOperands op args = some (template, rhs) → PercentFormats state.heap template rhs out →
      Runs (.binary op) (.ok args state) (fromExcept out state)
  | select {state : State} {selector : Attribute} {args : List Value} {out : Outcome Value} :
      Attribute.Selects state selector args out → Runs (.select selector) (.ok args state) out

/-- Checked append reads the current cell and gives frozen rejection priority
over an active iterator. Only success changes the heap. -/
inductive Appends (state : State) (address : Address) (value : Value) : Outcome Value → Prop where
  | dangling : state.heap[address]? = none →
      Appends state address value (.error (.danglingAddress address) state)
  | wrongKind {cell : Cell} : state.heap[address]? = some cell →
      (∀ elements, cell.contents ≠ .list elements) →
      Appends state address value (.error (.wrongCellKind address) state)
  | frozen {elements : List Value} : state.heap[address]? = some ⟨.list elements, true⟩ →
      Appends state address value (.error (.frozen address) state)
  | active {elements : List Value} : state.heap[address]? = some ⟨.list elements, false⟩ →
      address ∈ state.iterators →
      Appends state address value (.error (.activeIteration address) state)
  | updated {elements : List Value} : state.heap[address]? = some ⟨.list elements, false⟩ →
      address ∉ state.iterators →
      Appends state address value (.ok (.scalar .none)
        { state with heap := state.heap.setIfInBounds address ⟨.list (elements ++ [value]), false⟩ })

/-- An edit reaches its field computation only after the receiver's guards.
A successful edit updates exactly one list cell. -/
inductive ListEdits (state : State) (address : Address)
    (fieldsEdit : List Value → Except Error (List Value) → Prop) : Outcome Unit → Prop where
  | dangling : state.heap[address]? = none →
      ListEdits state address fieldsEdit (.error (.danglingAddress address) state)
  | frozen {contents : Contents} : state.heap[address]? = some ⟨contents, true⟩ →
      ListEdits state address fieldsEdit (.error (.frozen address) state)
  | active {contents : Contents} : state.heap[address]? = some ⟨contents, false⟩ →
      address ∈ state.iterators →
      ListEdits state address fieldsEdit (.error (.activeIteration address) state)
  | wrongKind {contents : Contents} : state.heap[address]? = some ⟨contents, false⟩ →
      address ∉ state.iterators → (∀ elements, contents ≠ .list elements) →
      ListEdits state address fieldsEdit (.error (.wrongCellKind address) state)
  | editError {elements : List Value} {error : Error} :
      state.heap[address]? = some ⟨.list elements, false⟩ → address ∉ state.iterators →
      fieldsEdit elements (.error error) →
      ListEdits state address fieldsEdit (.error error state)
  | edited {elements replacement : List Value} :
      state.heap[address]? = some ⟨.list elements, false⟩ → address ∉ state.iterators →
      fieldsEdit elements (.ok replacement) → ListEdits state address fieldsEdit
        (.ok () { state with heap := state.heap.setIfInBounds address ⟨.list replacement, false⟩ })

/-- Dictionary clear checks the reached receiver and changes only its live
entry storage. The guard also applies to an empty table. -/
inductive DictClears (state : State) (address : Address) : Outcome Unit → Prop where
  | dangling : state.heap[address]? = none →
      DictClears state address (.error (.danglingAddress address) state)
  | frozen {contents : Contents} : state.heap[address]? = some ⟨contents, true⟩ →
      DictClears state address (.error (.frozen address) state)
  | active {contents : Contents} : state.heap[address]? = some ⟨contents, false⟩ →
      address ∈ state.iterators →
      DictClears state address (.error (.activeIteration address) state)
  | wrongKind {contents : Contents} : state.heap[address]? = some ⟨contents, false⟩ →
      address ∉ state.iterators → (∀ entries, contents ≠ .dict entries) →
      DictClears state address (.error (.wrongCellKind address) state)
  | cleared {entries : List Entry} : state.heap[address]? = some ⟨.dict entries, false⟩ →
      address ∉ state.iterators →
      DictClears state address (.ok () { state with heap := state.heap.setIfInBounds address ⟨.dict [], false⟩ })

/-- Big-step rules for resolved list operations. Each operand premise starts in
the state left by the preceding premise. A failed premise retains its state. -/
inductive Eval : {α : Type} → State → Code α → Outcome α → Prop where
  | scalar {s : State} {value : Starlark.Value} :
      Eval s (.scalar value) (.ok (.scalar value) s)
  | builtin {s : State} {id : Builtin} : Eval s (.builtin id) (.ok (.builtin id) s)
  | string {s : State} {text : String} : Eval s (.string text) (.ok (.string text) s)
  | bytes {s : State} {payload : Array UInt8} : Eval s (.bytes payload) (.ok (.bytes payload) s)
  | read {s : State} {ref : Ref} : Eval s (.read ref) (s.read ref)
  | list {s : State} {elements : Code (List Value)} {out : Outcome (List Value)} :
      Eval s elements out → Eval s (.list elements) (Outcome.resume out allocate)
  | tuple {s : State} {elements : Code (List Value)} {out : Outcome (List Value)} :
      Eval s elements out → Eval s (.tuple elements) (Outcome.resume out allocateTuple)
  | dict {s : State} {entries : Code (List Entry)} {out : Outcome (List Entry)} :
      Eval s entries out → Eval s (.dict entries) (Outcome.resume out allocateDict)
  | noEntries {s : State} : Eval s .noEntries (.ok [] s)
  | entry {s t u : State} {earlier : Code (List Entry)} {key value : Expr}
      {entries : List Entry} {k : Value} {out : Outcome Value} :
      Eval s earlier (.ok entries t) → Eval t key (.ok k u) → Eval u value out →
      Eval s (.entry earlier key value) (Outcome.resume out (addDisplayEntry entries k))
  | entryPrefixError {s t : State} {earlier : Code (List Entry)} {key value : Expr} {error : Error} :
      Eval s earlier (.error error t) → Eval s (.entry earlier key value) (.error error t)
  | entryKeyError {s t u : State} {earlier : Code (List Entry)} {key value : Expr}
      {entries : List Entry} {error : Error} :
      Eval s earlier (.ok entries t) → Eval t key (.error error u) →
      Eval s (.entry earlier key value) (.error error u)
  | empty {s : State} : Eval s .empty (.ok [] s)
  | cons {s t : State} {head : Expr} {tail : Code (List Value)} {value : Value}
      {out : Outcome (List Value)} :
      Eval s head (.ok value t) → Eval t tail out →
      Eval s (.cons head tail) (Outcome.resume out fun rest => pure (value :: rest))
  | consError {s t : State} {head : Expr} {tail : Code (List Value)} {error : Error} :
      Eval s head (.error error t) → Eval s (.cons head tail) (.error error t)
  | index {s t : State} {receiver index : Expr} {value : Value} {out : Outcome Value} :
      Eval s receiver (.ok value t) → Eval t index out →
      Eval s (.index receiver index) (Outcome.resume out (readIndex value))
  | indexReceiverError {s t : State} {receiver index : Expr} {error : Error} :
      Eval s receiver (.error error t) → Eval s (.index receiver index) (.error error t)
  | slice {s : State} {operands : Code (List Value)} {out : Outcome (List Value)} :
      Eval s operands out → Eval s (.slice operands) (Outcome.resume out readSliceOperands)
  | compare {s t u : State} {op : ComparisonOp} {left right : Expr} {a b : Value}
      {out : Except Error Bool} :
      Eval s left (.ok a t) → Eval t right (.ok b u) → Comparison.Tests u.heap a b op out →
      Eval s (.compare op left right) (Comparison.finish out u)
  | compareLeftError {s t : State} {op : ComparisonOp} {left right : Expr} {error : Error} :
      Eval s left (.error error t) → Eval s (.compare op left right) (.error error t)
  | compareRightError {s t u : State} {op : ComparisonOp} {left right : Expr} {a : Value} {error : Error} :
      Eval s left (.ok a t) → Eval t right (.error error u) → Eval s (.compare op left right) (.error error u)
  | scalarOp {s : State} {op : ScalarOp} {operands : Code (List Value)}
      {args : Outcome (List Value)} {out : Outcome Value} :
      Eval s operands args → op.Runs args out → Eval s (.scalarOp op operands) out
  | append {s t : State} {receiver argument : Expr} {address : Address} {out : Outcome Value} :
      Eval s receiver (.ok (.list address) t) → Eval t argument out →
      Eval s (.append receiver argument) (Outcome.resume out (appendAt address))
  | appendTargetError {s t : State} {receiver argument : Expr} {value : Value} :
      Eval s receiver (.ok value t) → (∀ address : Address, value ≠ .list address) →
      Eval s (.append receiver argument) (.error .appendTarget t)
  | appendReceiverError {s t : State} {receiver argument : Expr} {error : Error} :
      Eval s receiver (.error error t) → Eval s (.append receiver argument) (.error error t)
  | pass {s : State} : Eval s .pass (.ok () s)
  | eval {s : State} {expr : Expr} {out : Outcome Value} :
      Eval s expr out → Eval s (.eval expr) (Outcome.resume out fun _ => pure ())
  | assign {s : State} {binding : Binding} {rhs : Expr} {out : Outcome Value} :
      Eval s rhs out → Eval s (.assign binding rhs) (Outcome.resume out (bindValue binding))
  | setIndex {s t u : State} {receiver index rhs : Expr} {value target : Value} {out : Outcome Value} :
      Eval s rhs (.ok value t) → Eval t receiver (.ok target u) → Eval u index out →
      Eval s (.setIndex receiver index rhs) (Outcome.resume out fun i => writeIndex target i value)
  | setIndexReceiverError {s t u : State} {receiver index rhs : Expr} {value : Value}
      {error : Error} :
      Eval s rhs (.ok value t) → Eval t receiver (.error error u) →
      Eval s (.setIndex receiver index rhs) (.error error u)
  | setIndexRhsError {s t : State} {receiver index rhs : Expr} {error : Error} :
      Eval s rhs (.error error t) → Eval s (.setIndex receiver index rhs) (.error error t)
  | seq {s t : State} {first rest : Stmt} {out : Outcome Unit} :
      Eval s first (.ok () t) → Eval t rest out → Eval s (.seq first rest) out
  | seqError {s t : State} {first rest : Stmt} {error : Error} :
      Eval s first (.error error t) → Eval s (.seq first rest) (.error error t)

end Silmaril.Languages.Starlark.Lists
