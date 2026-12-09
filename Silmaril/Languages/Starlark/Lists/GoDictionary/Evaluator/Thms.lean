module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Lookup
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Refinement

public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator

/-- Successful replay certifies the slot invariant and the exact ordered canonical rows. -/
theorem build_related (heap : Heap) (seed : TextHash.Seed) (rows : List Entry)
    (table : Deletion.Table) (built : build heap seed rows = some table) :
    Abstraction.Related heap (Abstraction.Tuple.profileWith heap (some seed)) table rows (some seed) :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.build_related heap seed rows table built

/-- Admission guarantees total physical probing and the same full entry or miss. -/
theorem lookup_admitted (seed : TextHash.Seed) (state : State) (address : Lists.Address)
    (key : Value) (rows : List Entry) (table : Deletion.Table) (query : Abstraction.KeyObservation)
    (live : Comparison.dictionaryEntries state.heap address = .ok rows)
    (admitted : Abstraction.Tuple.profileWith state.heap (some seed) key = some query)
    (built : build state.heap seed rows = some table) :
    lookup seed state address key = .ok (findEntry query.code rows) ∧
      Comparison.lookupDictionary state.heap address key = .ok (findEntry query.code rows) :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.lookup_admitted seed state address key
    rows table query live admitted built

/-- The primitive preserves all of the reached state, including on rejection. -/
theorem apply_state (seed : TextHash.Seed) (op : Operation) (receiver key : Value) (state : State) :
    (apply seed op receiver key state).state = state :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.apply_state seed op receiver key state

/-- Subscript, membership and negated membership agree on admitted results and reached runtime errors. -/
theorem apply_refines (seed : TextHash.Seed) (op : Operation) (receiver key : Value) (state : State)
    (out : Outcome Value) (observed : (apply seed op receiver key state).toCanonical = some out) :
    op.canonical receiver key state = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.apply_refines seed op receiver key state out observed

/-- Reuse actual operand denotations, so the refinement includes their order and effects. -/
theorem eval_refines (program : Functions.Program) (seed : TextHash.Seed)
    (expression : Functions.Lowering.Expr) (state : State) (out : Outcome Value)
    (observed : (eval program seed expression state).toCanonical = some out) :
    Functions.Lowering.denoteExpr program (List.range program.size) expression state = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.eval_refines program seed expression state out observed

/-- Both checked entry points use the same validation and reach the same result on projection. -/
theorem runChecked_refines (program : Functions.Program) (seed : TextHash.Seed)
    (expression : Functions.Lowering.Expr) (state : State) (out : Outcome Value)
    (observed : (runChecked program seed expression state).map Result.toCanonical = .ok (some out)) :
    Functions.runChecked program (.returnExpr expression) state =
      .ok (Outcome.resume out fun value reached => .ok (.returned value) reached) :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.runChecked_refines program seed expression state out observed

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator
