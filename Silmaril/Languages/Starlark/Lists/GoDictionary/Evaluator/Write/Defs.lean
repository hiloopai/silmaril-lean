module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Defs
public import Silmaril.Languages.Starlark.Lists.GoDictionary.Guards.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Write

open Functions (Program)
open Functions.Lowering (denoteExpr)

/-- Project the active-iterator test at this address. Freeze takes
precedence, so the count is unobservable on the frozen path. -/
def guardView (state : State) (address : Lists.Address) (frozen : Bool) : Guards.Table :=
  { frozen, activeIterators := if !frozen && state.iterators.contains address then 1 else 0 }

/-- Install the checked projection at the original address, preserving sharing. -/
def install (state : State) (address : Lists.Address)
    (profile : Abstraction.KeyProfile) (table : Deletion.Table) : Result Unit :=
  match table.entries.mapM (Abstraction.observeRow profile) with
  | none => .error (.outside (.rows address)) state
  | some rows => .ok () { state with heap := state.heap.setIfInBounds address ⟨.dict rows, false⟩ }

/-- Check address, mutation guards, cell kind and canonical key validity in
that order. Build and mutate the physical snapshot only on the open path. -/
def atAddress (seed : TextHash.Seed) (address : Lists.Address) (key value : Value) (state : State) :
    Result Unit :=
  match state.heap[address]? with
  | none => .error (.runtime (.danglingAddress address)) state
  | some cell =>
    let guard := guardView state address cell.frozen
    match guard.rejection with
    | some reason => .error (.runtime (reason.canonicalError address)) state
    | none =>
      match cell.contents with
      | .dict entries =>
        match state.keyOf key with
        | .error error => .error (.runtime error) state
        | .ok _ =>
          let profile := Abstraction.Tuple.profileWith state.heap (some seed)
          if (profile key).isNone then .error (.outside (.key key)) state
          else
            match build state.heap seed entries with
            | none => .error (.outside (.rows address)) state
            | some rows =>
              let table := { guard with contents := some rows }
              match Guards.set state.heap table key value (some seed) with
              | .error (.guard reason) _ => .error (.runtime (reason.canonicalError address)) state
              | .error (.table error) _ => .error (.outside (.physical error)) state
              | .ok () next => install state address profile next.rows
      | _ => .error (.runtime (.wrongCellKind address)) state

def apply (seed : TextHash.Seed) (receiver key value : Value) (state : State) : Result Unit :=
  match receiver with
  | .dict address => atAddress seed address key value state
  | .list _ => .error (.outside (.receiver receiver)) state
  | .bytes _ => .error (.runtime .bytesAssignmentTarget) state
  | _ => .error (.runtime .assignmentTarget) state

/-- The RHS, receiver and key use the canonical expression evaluator. Select
the write only after all three operands have completed in that order. -/
def eval (program : Program) (seed : TextHash.Seed)
    (receiver subscript rhs : Functions.Lowering.Expr) (state : State) : Result Unit :=
  let run := denoteExpr program (List.range program.size)
  match Outcome.resume (run rhs state) (fun value afterRhs =>
      Outcome.resume (run receiver afterRhs) fun target afterReceiver =>
        Outcome.resume (run subscript afterReceiver) fun key reached => .ok (target, key, value) reached) with
  | .error error reached => .error (.runtime error) reached
  | .ok (target, key, value) reached => apply seed target key value reached

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Write
