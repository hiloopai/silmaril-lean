module

public import Silmaril.Languages.Starlark.Functions.Expressions.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Store.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions

open Lists
open Lists.Iteration
  (Flow Suite Runs SequentialCursor CursorRuns LoopTarget BindsTarget truth acquireForIn restoreIterators enterIterator)

/-- A named-target operation either propagates the RHS fault, takes the
existing augmentation path, or plans a detached set result before the store. -/
inductive FinishesNameAugment (named : Bool) (op : AugmentedOp) (target : Binding)
    (previous : Lists.Value) : Outcome Lists.Value → Outcome Flow → Prop where
  | rhsFault {error state} : FinishesNameAugment named op target previous (.error error state) (.error error state)
  | ordinary {value state} : namedSetOperation named op previous value = none →
      FinishesNameAugment named op target previous (.ok value state)
        (Outcome.resume (applyNamedAugmented named op previous value state) fun result next =>
          .ok .next (next.write target result))
  | union {value state left right out} : namedSetOperation named op previous value = some (.union left right) →
      GoSet.Unions state left (some (.set right)) out → FinishesNameAugment named op target previous (.ok value state)
        (out.resume fun result next => .ok .next (next.write target result))
  | difference {value state left right out} : namedSetOperation named op previous value = some (.difference left right) →
      GoSet.Differences state left (.set right) out → FinishesNameAugment named op target previous (.ok value state)
        (out.resume fun result next => .ok .next (next.write target result))
  | intersection {value state left right out} : namedSetOperation named op previous value = some (.intersection left right) →
      GoSet.Intersections state left (.set right) out → FinishesNameAugment named op target previous (.ok value state)
        (out.resume fun result next => .ok .next (next.write target result))
  | symmetricDifference {value state left right out} :
      namedSetOperation named op previous value = some (.symmetricDifference left right) →
      GoSet.SymmetricDifferences state left (.set right) out → FinishesNameAugment named op target previous (.ok value state)
        (out.resume fun result next => .ok .next (next.write target result))

/-- The detached computations are given by the ordinary independent set rules. -/
inductive AppliesIndexedSet (state : State) : IndexedSetOperation → Outcome Lists.Value → Prop where
  | union {left right out} : GoSet.Unions state left (some (.set right)) out →
      AppliesIndexedSet state (.union left right) out
  | difference {left right out} : GoSet.Differences state left (.set right) out →
      AppliesIndexedSet state (.difference left right) out
  | intersection {left right out} : GoSet.Intersections state left (.set right) out →
      AppliesIndexedSet state (.intersection left right) out
  | symmetricDifference {left right out} : GoSet.SymmetricDifferences state left (.set right) out →
      AppliesIndexedSet state (.symmetricDifference left right) out

/-- A direct indexed continuation computes the operation in the RHS state
before attempting the store through the saved descriptor. -/
inductive FinishesIndexAugment (target index : Lists.Value) (op : AugmentedOp) (previous : Lists.Value) :
    Outcome Lists.Value → Outcome Flow → Prop where
  | rhsFault {error state} : FinishesIndexAugment target index op previous (.error error state) (.error error state)
  | ordinary {value state} : indexedSetOperation target op previous value = none →
      FinishesIndexAugment target index op previous (.ok value state)
        (Outcome.resume (applyAugmented op previous value state) fun result next =>
          Outcome.resume (writeIndex target index result next) fun _ => pure .next)
  | setOperation {value state operation out} : indexedSetOperation target op previous value = some operation →
      AppliesIndexedSet state operation out →
      FinishesIndexAugment target index op previous (.ok value state)
        (Outcome.resume out fun result next => Outcome.resume (writeIndex target index result next) fun _ => pure .next)

mutual
/-- Big-step rules over the available declarations. The same declaration may
be invoked again after a call completes, but not while it is active. -/
inductive Exec (program : Program) : List DeclarationId → State → Body → Outcome Flow → Prop where
  | total {available : List DeclarationId} {s : State} {suite : Suite 0} {out : Outcome Flow} :
      Runs s (.suite suite) out → Exec program available s (.total suite) out
  | returnExpr {available : List DeclarationId} {s : State} {value : Lowering.Expr}
      {out : Outcome Lists.Value} :
      ExecExpr program available s value out →
      Exec program available s (.returnExpr value) (Outcome.resume out fun result => pure (.returned result))
  | assignExpr {available : List DeclarationId} {s : State} {target : Binding}
      {value : Lowering.Expr} {out : Outcome Lists.Value} :
      ExecExpr program available s value out →
      Exec program available s (.assignExpr target value)
        (Outcome.resume out fun result next => .ok .next (next.write target result))
  | assignTargetExpr {available : List DeclarationId} {s t : State} {target : LoopTarget}
      {rhs : Lowering.Expr} {value : Lists.Value} {out : Outcome Unit} :
      ExecExpr program available s rhs (.ok value t) → BindsTarget t value target out →
      Exec program available s (.assignTargetExpr target rhs) (Outcome.resume out fun () => pure .next)
  | assignTargetExprRhsError {available : List DeclarationId} {s t : State} {target : LoopTarget}
      {rhs : Lowering.Expr} {error : Error} :
      ExecExpr program available s rhs (.error error t) →
      Exec program available s (.assignTargetExpr target rhs) (.error error t)
  | assignScoped {available : List DeclarationId} {s : State} {target : Binding}
      {locals : List Binding} {body : Body} {out : Outcome Flow} :
      Exec program available (locals.foldl State.allocateSlot s) body out →
      Exec program available s (.assignScoped target locals body) (completeCall s (some target) out)
  | assignTargetScoped {available : List DeclarationId} {s t : State} {target : LoopTarget}
      {rhs : Body} {value : Lists.Value} {out : Outcome Unit} :
      Exec program available s rhs (.ok (.returned value) t) →
      BindsTarget (restoreCaller s t) value target out →
      Exec program available s (.assignTargetScoped target rhs) (Outcome.resume out fun () => pure .next)
  | assignTargetScopedError {available : List DeclarationId} {s t : State} {target : LoopTarget}
      {rhs : Body} {error : Error} :
      Exec program available s rhs (.error error t) →
      Exec program available s (.assignTargetScoped target rhs) (.error error (restoreCaller s t))
  | assignTargetScopedSignal {available : List DeclarationId} {s t : State} {target : LoopTarget}
      {rhs : Body} {signal : Flow} :
      Exec program available s rhs (.ok signal t) →
      (∀ value, signal ≠ .returned value) →
      Exec program available s (.assignTargetScoped target rhs) (.ok signal (restoreCaller s t))
  | setIndexExpr {available : List DeclarationId} {s t u : State}
      {receiver subscript rhs : Lowering.Expr} {value target : Lists.Value} {out : Outcome Lists.Value} :
      ExecExpr program available s rhs (.ok value t) →
      ExecExpr program available t receiver (.ok target u) →
      ExecExpr program available u subscript out →
      Exec program available s (.setIndexExpr receiver subscript rhs)
        (Outcome.resume out fun index next =>
          Outcome.resume (writePlainIndex target index value next) fun _ => pure .next)
  | setIndexExprReceiverError {available : List DeclarationId} {s t u : State}
      {receiver subscript rhs : Lowering.Expr} {value : Lists.Value} {error : Error} :
      ExecExpr program available s rhs (.ok value t) →
      ExecExpr program available t receiver (.error error u) →
      Exec program available s (.setIndexExpr receiver subscript rhs) (.error error u)
  | setIndexExprRhsError {available : List DeclarationId} {s t : State}
      {receiver subscript rhs : Lowering.Expr} {error : Error} :
      ExecExpr program available s rhs (.error error t) →
      Exec program available s (.setIndexExpr receiver subscript rhs) (.error error t)
  | setFieldExpr {available : List DeclarationId} {s t u : State}
      {site : Modules.Resolve.FieldAssignmentSite} {receiver rhs : Lowering.Expr} {value target : Lists.Value} :
      ExecExpr program available s rhs (.ok value t) →
      ExecExpr program available t receiver (.ok target u) →
      Exec program available s (.setFieldExpr site receiver rhs)
        (Outcome.resume (Builtins.HostObject.Store.write target site.name value u) fun () => pure .next)
  | setFieldExprReceiverError {available : List DeclarationId} {s t u : State}
      {site : Modules.Resolve.FieldAssignmentSite} {receiver rhs : Lowering.Expr} {value : Lists.Value} {error : Error} :
      ExecExpr program available s rhs (.ok value t) →
      ExecExpr program available t receiver (.error error u) →
      Exec program available s (.setFieldExpr site receiver rhs) (.error error u)
  | setFieldExprRhsError {available : List DeclarationId} {s t : State}
      {site : Modules.Resolve.FieldAssignmentSite} {receiver rhs : Lowering.Expr} {error : Error} :
      ExecExpr program available s rhs (.error error t) →
      Exec program available s (.setFieldExpr site receiver rhs) (.error error t)
  | augmentIndexExpr {available : List DeclarationId} {s t u v : State} {op : AugmentedOp}
      {receiver subscript rhs : Lowering.Expr} {target index previous : Lists.Value} {out : Outcome Lists.Value} {finished : Outcome Flow} :
      ExecExpr program available s receiver (.ok target t) →
      ExecExpr program available t subscript (.ok index u) →
      readIndex target index u = .ok previous v →
      ExecExpr program available v rhs out →
      FinishesIndexAugment target index op previous out finished →
      Exec program available s (.augmentIndexExpr op receiver subscript rhs) finished
  | augmentIndexExprReadError {available : List DeclarationId} {s t u v : State} {op : AugmentedOp}
      {receiver subscript rhs : Lowering.Expr} {target index : Lists.Value} {error : Error} :
      ExecExpr program available s receiver (.ok target t) →
      ExecExpr program available t subscript (.ok index u) →
      readIndex target index u = .error error v →
      Exec program available s (.augmentIndexExpr op receiver subscript rhs) (.error error v)
  | augmentIndexExprSubscriptError {available : List DeclarationId} {s t u : State} {op : AugmentedOp}
      {receiver subscript rhs : Lowering.Expr} {target : Lists.Value} {error : Error} :
      ExecExpr program available s receiver (.ok target t) →
      ExecExpr program available t subscript (.error error u) →
      Exec program available s (.augmentIndexExpr op receiver subscript rhs) (.error error u)
  | augmentIndexExprReceiverError {available : List DeclarationId} {s t : State} {op : AugmentedOp}
      {receiver subscript rhs : Lowering.Expr} {error : Error} :
      ExecExpr program available s receiver (.error error t) →
      Exec program available s (.augmentIndexExpr op receiver subscript rhs) (.error error t)
  | augmentSavedIndex {available : List DeclarationId} {state : State} {op : AugmentedOp}
      {receiver subscript previous rhs : Binding} {target index old value : Lists.Value} {out : Outcome Flow} :
      savedIndexOperands state receiver subscript previous rhs = .ok (target, index, old, value) →
      FinishesIndexAugment target index op old (.ok value state) out →
      Exec program available state (.augmentSavedIndex op receiver subscript previous rhs) out
  | augmentSavedIndexReadError {available : List DeclarationId} {state : State} {op : AugmentedOp}
      {receiver subscript previous rhs : Binding} {error : Error} :
      savedIndexOperands state receiver subscript previous rhs = .error error →
      Exec program available state (.augmentSavedIndex op receiver subscript previous rhs) (.error error state)
  | augmentNameExpr {available : List DeclarationId} {s t : State} {op : AugmentedOp}
      {target : Binding} {rhs : Lowering.Expr} {previous : Lists.Value} {named : Bool}
      {rhsOut : Outcome Lists.Value} {out : Outcome Flow} :
      s.read (.bound target) = .ok previous t →
      ExecExpr program available t rhs rhsOut →
      FinishesNameAugment named op target previous rhsOut out →
      Exec program available s (.augmentNameExpr op target rhs named) out
  | augmentNameExprReadError {available : List DeclarationId} {s t : State} {op : AugmentedOp}
      {target : Binding} {rhs : Lowering.Expr} {error : Error} {named : Bool} :
      s.read (.bound target) = .error error t →
      Exec program available s (.augmentNameExpr op target rhs named) (.error error t)
  | assignIntegerAdd {available : List DeclarationId} {s : State} {target left right : Binding} :
      Exec program available s (.assignIntegerAdd target left right) (assignIntegerAdd target left right s)
  | evalExpr {available : List DeclarationId} {s : State} {value : Lowering.Expr}
      {out : Outcome Lists.Value} :
      ExecExpr program available s value out →
      Exec program available s (.evalExpr value) (Outcome.resume out fun _ => pure .next)
  | evalScoped {available : List DeclarationId} {s : State} {code : Body} {out : Outcome Flow} :
      Exec program available s code out →
      Exec program available s (.evalScoped code) (completeCall s none out)
  | withTemporaryBindings {available : List DeclarationId} {s : State} {names : List Binding}
      {code : Body} {out : Outcome Flow} :
      Exec program available (enterTemporaryBindings names s) code out →
      Exec program available s (.withTemporaryBindings names code) (restoreTemporaryBindings names s out)
  | insertDictEntry {available : List DeclarationId} {s : State} {receiver key value : Binding} :
      Exec program available s (.insertDictEntry receiver key value) (insertDictEntry receiver key value s)
  | seq {available : List DeclarationId} {s t : State} {first rest : Body} {out : Outcome Flow} :
      Exec program available s first (.ok .next t) → Exec program available t rest out →
      Exec program available s (.seq first rest) out
  | seqStop {available : List DeclarationId} {s t : State} {first rest : Body} {signal : Flow} :
      Exec program available s first (.ok signal t) → signal ≠ .next →
      Exec program available s (.seq first rest) (.ok signal t)
  | seqError {available : List DeclarationId} {s t : State} {first rest : Body} {error : Error} :
      Exec program available s first (.error error t) →
      Exec program available s (.seq first rest) (.error error t)
  | branch {available : List DeclarationId} {s t : State} {test : Lists.Expr} {yes no : Body}
      {value : Outcome Lists.Value} {flag : Bool} {out : Outcome Flow} :
      Eval s test value → Outcome.resume value truth = .ok flag t →
      Exec program available t (if flag then yes else no) out →
      Exec program available s (.branch test yes no) out
  | branchError {available : List DeclarationId} {s t : State} {test : Lists.Expr} {yes no : Body}
      {value : Outcome Lists.Value} {error : Error} :
      Eval s test value → Outcome.resume value truth = .error error t →
      Exec program available s (.branch test yes no) (.error error t)
  | branchExpr {available : List DeclarationId} {s t : State} {test : Lowering.Expr} {yes no : Body}
      {value : Outcome Lists.Value} {flag : Bool} {out : Outcome Flow} :
      ExecExpr program available s test value → Outcome.resume value truth = .ok flag t →
      Exec program available t (if flag then yes else no) out →
      Exec program available s (.branchExpr test yes no) out
  | branchExprError {available : List DeclarationId} {s t : State} {test : Lowering.Expr}
      {yes no : Body} {value : Outcome Lists.Value} {error : Error} :
      ExecExpr program available s test value → Outcome.resume value truth = .error error t →
      Exec program available s (.branchExpr test yes no) (.error error t)
  | forIn {available : List DeclarationId} {s t : State} {target : LoopTarget} {iterable : Lists.Expr}
      {body : Body} {value : Outcome Lists.Value} {guard : Option Address}
      {cursor : SequentialCursor} {out : Outcome Flow} :
      Eval s iterable value → Outcome.resume value acquireForIn = .ok (guard, cursor) t →
      ExecCursor program available target body cursor (enterIterator t guard) out →
      Exec program available s (.forIn target iterable body) (restoreIterators t.iterators out)
  | forError {available : List DeclarationId} {s t : State} {target : LoopTarget}
      {iterable : Lists.Expr} {body : Body} {value : Outcome Lists.Value} {error : Error} :
      Eval s iterable value → Outcome.resume value acquireForIn = .error error t →
      Exec program available s (.forIn target iterable body) (.error error t)
  | forInExpr {available : List DeclarationId} {s t : State} {target : LoopTarget}
      {iterable : Lowering.Expr} {body : Body} {value : Outcome Lists.Value} {guard : Option Address}
      {cursor : SequentialCursor} {out : Outcome Flow} :
      ExecExpr program available s iterable value → Outcome.resume value acquireForIn = .ok (guard, cursor) t →
      ExecCursor program available target body cursor (enterIterator t guard) out →
      Exec program available s (.forInExpr target iterable body) (restoreIterators t.iterators out)
  | forInExprError {available : List DeclarationId} {s t : State} {target : LoopTarget}
      {iterable : Lowering.Expr} {body : Body} {value : Outcome Lists.Value} {error : Error} :
      ExecExpr program available s iterable value → Outcome.resume value acquireForIn = .error error t →
      Exec program available s (.forInExpr target iterable body) (.error error t)
  | breakLoop {available : List DeclarationId} {s : State} :
      Exec program available s .breakLoop (.ok .breakLoop s)
  | continueLoop {available : List DeclarationId} {s : State} :
      Exec program available s .continueLoop (.ok .continueLoop s)
  | define {available : List DeclarationId} {s : State} {target : Binding} {id : DeclarationId}
      {defaults : Outcome (List Lists.Value)} :
      ExecExprs program available s (defaultOperands program id) defaults →
      Exec program available s (.define target id) (Outcome.resume defaults (define program target id))
  | call {available : List DeclarationId} {s t : State} {target : Option Binding}
      {callee : Lists.Expr} {arguments : Arguments} {operands : Outcome (List Lists.Value)}
      {plan : Prepared available} {out : Outcome Flow} :
      Eval s (Arguments.operands callee arguments) operands →
      Outcome.resume operands (prepare program available arguments) = .ok (.closure plan) t →
      Exec program (withoutDeclaration available plan.id) t plan.body out →
      Exec program available s (.call target callee arguments) (completeCall s target out)
  | callBuiltin {available : List DeclarationId} {s t : State} {target : Option Binding}
      {callee : Lists.Expr} {arguments : Arguments} {operands : Outcome (List Lists.Value)}
      {id : Builtin} {actual : Actual} {out : Outcome Lists.Value} {calls : Lowering.ClosureRuns available} :
      Eval s (Arguments.operands callee arguments) operands →
      Outcome.resume operands (prepare program available arguments) = .ok (.builtin id actual) t →
      (∀ plan next result, calls plan next result →
        Exec program (withoutDeclaration available plan.id) next plan.body result) →
      Lowering.InvokesWith program available calls t id actual out →
      Exec program available s (.call target callee arguments)
        (Outcome.resume out (writeCallResult target))
  | callError {available : List DeclarationId} {s t : State} {target : Option Binding}
      {callee : Lists.Expr} {arguments : Arguments} {operands : Outcome (List Lists.Value)}
      {error : Error} :
      Eval s (Arguments.operands callee arguments) operands →
      Outcome.resume operands (prepare program available arguments) = .error error t →
      Exec program available s (.call target callee arguments) (.error error t)

/-- Cursor bodies execute under the caller's available declaration set. -/
inductive ExecCursor (program : Program) :
    List DeclarationId → LoopTarget → Body → SequentialCursor → State → Outcome Flow → Prop where
  | runs {available : List DeclarationId} {target : LoopTarget} {body : Body} {cursor : SequentialCursor}
      {s : State} {out : Outcome Flow} {bodyRuns : State → Outcome Flow → Prop} :
      (∀ state result, bodyRuns state result → Exec program available state body result) →
      CursorRuns bodyRuns target cursor s out → ExecCursor program available target body cursor s out

/-- Expression operands in a body use the expression rules with closure
executions discharged under their reduced declaration sets. -/
inductive ExecExpr (program : Program) :
    List DeclarationId → State → Lowering.Expr → Outcome Lists.Value → Prop where
  | evaluates {available : List DeclarationId} {s : State} {expression : Lowering.Expr}
      {out : Outcome Lists.Value} {calls : Lowering.ClosureRuns available} :
      (∀ plan next result, calls plan next result →
        Exec program (withoutDeclaration available plan.id) next plan.body result) →
      Lowering.EvaluatesWith program available calls (fun _ => True) s expression out →
      ExecExpr program available s expression out

/-- A sequence of operands in one frame, with closure premises discharged
under their reduced declaration sets. -/
inductive ExecExprs (program : Program) :
    List DeclarationId → State → List Lowering.Expr → Outcome (List Lists.Value) → Prop where
  | evaluatesMany {available : List DeclarationId} {s : State} {expressions : List Lowering.Expr}
      {out : Outcome (List Lists.Value)} {calls : Lowering.ClosureRuns available} :
      (∀ plan next result, calls plan next result →
        Exec program (withoutDeclaration available plan.id) next plan.body result) →
      Lowering.EvaluatesManyWith program available calls (fun _ => True) s expressions out →
      ExecExprs program available s expressions out
end

abbrev ExecItems (program : Program) (available : List DeclarationId) (target : Binding)
    (body : Body) (items : List Lists.Value) : State → Outcome Flow → Prop :=
  ExecCursor program available target body (.counted (.items items))

end Silmaril.Languages.Starlark.Functions
