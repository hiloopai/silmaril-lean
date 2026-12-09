module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator

open Abstraction (lookupEntry)
open Functions (Program)
open Functions.Lowering (denoteExpr)

/-- Admission and physical failures are distinct from Starlark runtime errors. -/
inductive Rejection where
  | terminalAssignment
  | expression
  | receiver (value : Value)
  | key (key : Value)
  | rows (address : Lists.Address)
  | physical (error : GoDictionary.Error)
  deriving DecidableEq, Repr

inductive Error where
  | runtime (error : Lists.Error)
  | outside (reason : Rejection)
  deriving DecidableEq, Repr

abbrev Result := EStateM.Result Error State

def Result.toCanonical {α : Type} : Result α → Option (Outcome α)
  | .ok value state => some (.ok value state)
  | .error (.runtime error) state => some (.error error state)
  | .error (.outside _) _ => none

def Result.state {α : Type} : Result α → State
  | .ok _ state | .error _ state => state

/-- Reconstruct the ordered canonical rows alongside physical insertion. -/
def insertRow (heap : Heap) (seed : TextHash.Seed) (acc : Deletion.Table × List Entry)
    (row : Entry) : Option (Deletion.Table × List Entry) := do
  let observed ← Abstraction.Tuple.profileWith heap (some seed) row.key
  let table ← (Deletion.set heap acc.1 row.key row.value (some seed)).toOption
  return (table, putEntry ⟨row.key, observed.code, row.value⟩ acc.2)

/-- A snapshot is admitted if replay recovers exactly the live rows, including
their cached codes, original keys, order and values. -/
def build (heap : Heap) (seed : TextHash.Seed) (entries : List Entry) : Option Deletion.Table := do
  let (table, replayed) ← entries.foldlM (insertRow heap seed) (Deletion.Table.empty, [])
  if replayed = entries then some table else none

/-- Check the reached receiver and canonical key errors first. A valid
canonical key can still be excluded by the physical profile. -/
def lookup (seed : TextHash.Seed) (state : State) (address : Lists.Address)
    (key : Value) : Except Error (Option Entry) := do
  let entries ← (Comparison.dictionaryEntries state.heap address).mapError .runtime
  let _ ← (({ heap := state.heap } : State).keyOf key).mapError .runtime
  let profile := Abstraction.Tuple.profileWith state.heap (some seed)
  if (profile key).isNone then .error (.outside (.key key))
  let some table := build state.heap seed entries | .error (.outside (.rows address))
  (lookupEntry state.heap profile table key (some seed)).mapError fun error => .outside (.physical error)

inductive Operation where
  | index
  | member
  | notMember
  deriving DecidableEq, Repr

def Operation.finish (op : Operation) (key : Value) (found : Option Entry) : Except Lists.Error Value :=
  match op with
  | .index => match found with
    | some entry => .ok entry.value
    | none => .error (.missingKey key)
  | .member => .ok (.scalar (.bool found.isSome))
  | .notMember => .ok (.scalar (.bool found.isNone))

/-- Dispatch the corresponding canonical primitive on the reached operands. -/
def Operation.canonical (op : Operation) (receiver key : Value) : Meaning Value :=
  match op with
  | .index => readIndex receiver key
  | .member => Comparison.apply .mem key receiver
  | .notMember => Comparison.apply .notMem key receiver

/-- The read starts after operand evaluation and leaves that entire state intact. -/
def apply (seed : TextHash.Seed) (op : Operation) (receiver key : Value) (state : State) : Result Value :=
  match receiver with
  | .dict address =>
    match lookup seed state address key with
    | .error error => .error error state
    | .ok found =>
      match op.finish key found with
      | .ok value => .ok value state
      | .error error => .error (.runtime error) state
  | _ => .error (.outside (.receiver receiver)) state

/-- Evaluate the second operand only after the first succeeds. Membership's
receiver is the right operand. -/
def evalPair (seed : TextHash.Seed) (op : Operation) (left : Outcome Value)
    (right : Meaning Value) : Result Value :=
  match Outcome.resume left (fun a next => Outcome.resume (right next) fun b reached =>
      .ok (a, b) reached) with
  | .error error next => .error (.runtime error) next
  | .ok (a, b) next =>
    match op with
    | .index => apply seed op a b next
    | .member | .notMember => apply seed op b a next

/-- Only the root operator is dispatched through the physical profile.
The existing evaluator computes both operands in their original order. -/
def eval (program : Program) (seed : TextHash.Seed) (expression : Functions.Lowering.Expr)
    (state : State) : Result Value :=
  let run := denoteExpr program (List.range program.size)
  match expression with
  | .index receiver key => evalPair seed .index (run receiver state) (run key)
  | .compare .mem key receiver => evalPair seed .member (run key state) (run receiver)
  | .compare .notMem key receiver => evalPair seed .notMember (run key state) (run receiver)
  | _ => .error (.outside .expression) state

/-- Opt in after the ordinary resolved-call and loop-control checks. -/
def runChecked (program : Program) (seed : TextHash.Seed) (expression : Functions.Lowering.Expr) (state : State := {}) :
    Except Functions.CallStaticError (Result Value) := do
  Functions.validate program (.returnExpr expression)
  return eval program seed expression state

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator
