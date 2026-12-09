module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- A binary payload tests false exactly when it is empty. The first byte
need not be a valid UTF-8 prefix or a nonzero ordinal. -/
inductive BytesTruth (state : State) (payload : Array UInt8) : Outcome Bool → Prop where
  | empty : payload.toList = [] → BytesTruth state payload (.ok false state)
  | nonempty {byte tail} : payload.toList = byte :: tail → BytesTruth state payload (.ok true state)

/-- Materialization follows the order in which the cursor yields elements. -/
inductive CursorCollects : Cursor → List Value → Prop where
  | done {cursor : Cursor} : cursor.advance = none → CursorCollects cursor []
  | next {cursor rest : Cursor} {value : Value} {tail : List Value} :
      cursor.advance = some (value, rest) → CursorCollects rest tail →
      CursorCollects cursor (value :: tail)

/-- Read the reached source once and collect its cursor in order. The snapshot
adds the original values, including any shared addresses. -/
inductive ExtendsFields (state : State) (source : Value) (fields : List Value) :
    Except Error (List Value) → Prop where
  | readError {next : State} {error : Error} :
      acquireIterator source state = .error error next → ExtendsFields state source fields (.error error)
  | collected {next : State} {guard : Option Address} {cursor : Cursor} {items : List Value} :
      acquireIterator source state = .ok (guard, cursor) next → CursorCollects cursor items →
      ExtendsFields state source fields (.ok (fields ++ items))

/-- Validate and read the elements of one sequence node. -/
inductive UnpacksValue (s : State) (value : Value) (arity : Nat) : Outcome (List Value) → Prop where
  | items {values : List Value} {guard : Option Address} {cursor : Cursor} {t : State} :
      acquireIterator value s = .ok (guard, cursor) t → cursor.remaining = arity →
      CursorCollects cursor values → UnpacksValue s value arity (.ok values t)
  | arity {guard : Option Address} {cursor : Cursor} {t : State} :
      acquireIterator value s = .ok (guard, cursor) t → cursor.remaining ≠ arity →
      UnpacksValue s value arity (.error (.unpackArity arity cursor.remaining) t)
  | nonIterable {t : State} :
      acquireIterator value s = .error .notIterable t →
      UnpacksValue s value arity (.error (.unpackTarget value) t)
  | readError {error : Error} {t : State} :
      acquireIterator value s = .error error t → error ≠ .notIterable →
      UnpacksValue s value arity (.error error t)

mutual
/-- An unpack failure stops at that node. Child errors propagate their residual writes. -/
inductive BindsTarget : State → Value → LoopTarget → Outcome Unit → Prop where
  | name (s : State) (value : Value) (binding : Binding) :
      BindsTarget s value (.name binding) (.ok () (s.write binding value))
  | sequence {s t : State} {value : Value} {children : List LoopTarget} {values : List Value}
      {out : Outcome Unit} :
      UnpacksValue s value children.length (.ok values t) → BindsTargets t children values out →
      BindsTarget s value (.sequence children) out
  | unpackError {s t : State} {value : Value} {children : List LoopTarget} {error : Error} :
      UnpacksValue s value children.length (.error error t) →
      BindsTarget s value (.sequence children) (.error error t)

/-- Assign paired children in order after their parent has checked the arity. -/
inductive BindsTargets : State → List LoopTarget → List Value → Outcome Unit → Prop where
  | noTargets (s : State) (values : List Value) : BindsTargets s [] values (.ok () s)
  | noValues (s : State) (targets : List LoopTarget) : BindsTargets s targets [] (.ok () s)
  | next {s t : State} {target : LoopTarget} {rest : List LoopTarget} {value : Value}
      {values : List Value} {out : Outcome Unit} :
      BindsTarget s value target (.ok () t) → BindsTargets t rest values out →
      BindsTargets s (target :: rest) (value :: values) out
  | failed {s t : State} {target : LoopTarget} {rest : List LoopTarget} {value : Value}
      {values : List Value} {error : Error} :
      BindsTarget s value target (.error error t) →
      BindsTargets s (target :: rest) (value :: values) (.error error t)
end

/-- Step rules shared by the suite and checked-body loop judgments. -/
inductive CursorRuns (body : State → Outcome Flow → Prop) (target : LoopTarget) :
    SequentialCursor → State → Outcome Flow → Prop where
  | done {cursor : SequentialCursor} {s : State} :
      SequentialSteps cursor none → CursorRuns body target cursor s (.ok .next s)
  | advance {cursor rest : SequentialCursor} {s u t : State} {value : Value} {signal : Flow} {out : Outcome Flow} :
      SequentialSteps cursor (some (value, rest)) → BindsTarget s value target (.ok () u) → body u (.ok signal t) →
      (signal = .next ∨ signal = .continueLoop) → CursorRuns body target rest t out →
      CursorRuns body target cursor s out
  | breakLoop {cursor rest : SequentialCursor} {s u t : State} {value : Value} :
      SequentialSteps cursor (some (value, rest)) → BindsTarget s value target (.ok () u) → body u (.ok .breakLoop t) →
      CursorRuns body target cursor s (.ok .next t)
  | returned {cursor rest : SequentialCursor} {s u t : State} {value result : Value} :
      SequentialSteps cursor (some (value, rest)) → BindsTarget s value target (.ok () u) →
      body u (.ok (.returned result) t) →
      CursorRuns body target cursor s (.ok (.returned result) t)
  | failed {cursor rest : SequentialCursor} {s u t : State} {value : Value} {error : Error} :
      SequentialSteps cursor (some (value, rest)) → BindsTarget s value target (.ok () u) → body u (.error error t) →
      CursorRuns body target cursor s (.error error t)
  | bindingError {cursor rest : SequentialCursor} {s t : State} {value : Value} {error : Error} :
      SequentialSteps cursor (some (value, rest)) → BindsTarget s value target (.error error t) →
      CursorRuns body target cursor s (.error error t)

/-- A successful setup supplies the original insertion sequence, with one
mutable guard to install; setup itself leaves the entire state unchanged. -/
inductive AcquiresSet (state : State) (address : Address) : Outcome (Option Address × Cursor) → Prop where
  | readFault {error : Error} : GoSet.Runtime.Observes state.heap address (.error error) →
      AcquiresSet state address (.error error state)
  | invalid {members : List Value} {frozen : Bool} {error : Error} :
      GoSet.Runtime.Observes state.heap address (.ok (members, frozen)) →
      GoSet.Snapshot.CodesMembers GoSet.Runtime.inputLimit members (.error error) →
      AcquiresSet state address (.error error state)
  | ready {members : List Value} {frozen : Bool} {codes : List ScalarKey} :
      GoSet.Runtime.Observes state.heap address (.ok (members, frozen)) →
      GoSet.Snapshot.CodesMembers GoSet.Runtime.inputLimit members (.ok codes) →
      AcquiresSet state address (.ok (if frozen then none else some address, .items members) state)

/-- Rules after evaluating a set operand. Retirement restores the incoming
stack without dropping any other reached effects, for any cursor exit. -/
inductive SetForRuns (body : State → Outcome Flow → Prop) (target : LoopTarget)
    (state : State) (address : Address) : Outcome Flow → Prop where
  | setupFault {error : Error} : AcquiresSet state address (.error error state) →
      SetForRuns body target state address (.error error state)
  | iterate {guard : Option Address} {cursor : Cursor} {out : Outcome Flow} :
      AcquiresSet state address (.ok (guard, cursor) state) →
      CursorRuns body target (.counted cursor) (enterIterator state guard) out →
      SetForRuns body target state address (restoreIterators state.iterators out)

/-- Suite and cursor judgments share one induction principle. -/
inductive Work where
  | suite {depth : Nat} (code : Suite depth)
  | cursor {depth : Nat} (target : LoopTarget) (body : Suite depth) (remaining : SequentialCursor)

abbrev Work.items {depth : Nat} (target : Binding) (body : Suite depth) (remaining : List Value) : Work :=
  .cursor target body (.counted (.items remaining))

/-- Collection loops own a guard while the body runs. On exit, every loop
restores the iterator stack from before it entered. -/
inductive Runs : State → Work → Outcome Flow → Prop where
  | atomic {depth : Nat} {s : State} {stmt : Stmt} {out : Outcome Unit} :
      Eval s stmt out → Runs s (.suite (.atomic (depth := depth) stmt))
        (Outcome.resume out fun () => pure .next)
  | seq {depth : Nat} {s t : State} {first rest : Suite depth} {out : Outcome Flow} :
      Runs s (.suite first) (.ok .next t) → Runs t (.suite rest) out →
      Runs s (.suite (.seq first rest)) out
  | seqStop {depth : Nat} {s t : State} {first rest : Suite depth} {signal : Flow} :
      Runs s (.suite first) (.ok signal t) → signal ≠ .next →
      Runs s (.suite (.seq first rest)) (.ok signal t)
  | seqError {depth : Nat} {s t : State} {first rest : Suite depth} {error : Error} :
      Runs s (.suite first) (.error error t) →
      Runs s (.suite (.seq first rest)) (.error error t)
  | branch {depth : Nat} {s t : State} {test : Expr} {yes no : Suite depth}
      {value : Outcome Value} {flag : Bool} {out : Outcome Flow} :
      Eval s test value → Outcome.resume value truth = .ok flag t →
      Runs t (.suite (if flag then yes else no)) out →
      Runs s (.suite (.branch test yes no)) out
  | branchError {depth : Nat} {s t : State} {test : Expr} {yes no : Suite depth}
      {value : Outcome Value} {error : Error} :
      Eval s test value → Outcome.resume value truth = .error error t →
      Runs s (.suite (.branch test yes no)) (.error error t)
  | forIn {depth : Nat} {s t : State} {target : LoopTarget} {iterable : Expr}
      {body : Suite (depth + 1)} {value : Outcome Value} {guard : Option Address}
      {cursor : SequentialCursor} {out : Outcome Flow} :
      Eval s iterable value → Outcome.resume value acquireForIn = .ok (guard, cursor) t →
      Runs (enterIterator t guard) (.cursor target body cursor) out →
      Runs s (.suite (.forIn target iterable body)) (restoreIterators t.iterators out)
  | forError {depth : Nat} {s t : State} {target : LoopTarget} {iterable : Expr}
      {body : Suite (depth + 1)} {value : Outcome Value} {error : Error} :
      Eval s iterable value → Outcome.resume value acquireForIn = .error error t →
      Runs s (.suite (.forIn target iterable body)) (.error error t)
  | breakLoop {depth : Nat} {s : State} :
      Runs s (.suite (.breakLoop (depth := depth))) (.ok .breakLoop s)
  | continueLoop {depth : Nat} {s : State} :
      Runs s (.suite (.continueLoop (depth := depth))) (.ok .continueLoop s)
  | ret {depth : Nat} {s : State} {value : Expr} {out : Outcome Value} :
      Eval s value out → Runs s (.suite (.ret (depth := depth) value))
        (Outcome.resume out fun result => pure (.returned result))
  | cursor {depth : Nat} {s : State} {target : LoopTarget} {body : Suite depth}
      {remaining : SequentialCursor} {out : Outcome Flow} {bodyRuns : State → Outcome Flow → Prop} :
      (∀ state result, bodyRuns state result → Runs state (.suite body) result) →
      CursorRuns bodyRuns target remaining s out → Runs s (.cursor target body remaining) out

end Silmaril.Languages.Starlark.Lists.Iteration
