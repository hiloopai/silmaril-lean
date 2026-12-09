module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Write.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Write.Refinement

public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Write

/-- An admitted write commits exactly the canonical ordered rows at the
original address and preserves the rest of the reached state. -/
theorem atAddress_admitted (seed : TextHash.Seed) (state : State) (address : Lists.Address)
    (entries : List Entry) (key value : Value) (table : Deletion.Table) (query : Abstraction.KeyObservation)
    (live : state.heap[address]? = some ⟨.dict entries, false⟩)
    (inactive : address ∉ state.iterators)
    (admitted : Abstraction.Tuple.profileWith state.heap (some seed) key = some query)
    (built : build state.heap seed entries = some table) :
    let rows := putEntry ⟨key, query.code, value⟩ entries
    let after := { state with heap := state.heap.setIfInBounds address ⟨.dict rows, false⟩ }
    atAddress seed address key value state = .ok () after ∧
      writeDict address key value state = .ok () after :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Write.atAddress_admitted seed state address
    entries key value table query live inactive admitted built

/-- Projected write results agree with the canonical runtime result including
the reached store, guard rejection and key validation errors. -/
theorem apply_refines (seed : TextHash.Seed) (state : State) (receiver key value : Value)
    (out : Outcome Unit) (observed : (apply seed receiver key value state).toCanonical = some out) :
    writePlainIndex receiver key value state = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Write.apply_refines seed state receiver key value out observed

/-- Operand effects and failures follow the ordinary RHS, receiver, key order. -/
theorem eval_refines (program : Functions.Program) (seed : TextHash.Seed)
    (receiver subscript rhs : Functions.Lowering.Expr) (state : State) (out : Outcome Unit)
    (observed : (eval program seed receiver subscript rhs state).toCanonical = some out) :
    let run := Functions.Lowering.denoteExpr program (List.range program.size)
    Outcome.resume (run rhs state) (fun value afterRhs =>
      Outcome.resume (run receiver afterRhs) (fun target afterReceiver =>
        Outcome.resume (run subscript afterReceiver) (fun key => writePlainIndex target key value))) = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Write.eval_refines program seed
    receiver subscript rhs state out observed

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Write
