module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.Defs

/-! Raw action and relation order observed at the enumerator's extraction call. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Ordered

open Enumerator
open Silmaril.Logic.Smt

def natural : SE → Option Nat
  | .atom s => s.toNat?
  | _ => none

structure Event where
  aid : Nat
  term : Nat
  deriving BEq

structure Relation where
  name : String
  edges : List (Nat × Nat)
  deriving BEq

structure Execution where
  iteration : Nat
  functionKey : Nat
  initialTid : Int
  events : List Event
  projectedEvents : List Event
  relations : List Relation
  raceFree : Bool
  deriving BEq

structure Capture where
  functionKey : Nat
  executions : List Execution
  deriving BEq

def eventOf : SE → Option Event
  | .list [a,t] => do return ⟨← natural a,← natural t⟩
  | _ => none

def edgeOf : SE → Option (Nat × Nat)
  | .list [a,b] => do return (← natural a,← natural b)
  | _ => none

def relationOf : SE → Option Relation
  | .list [.atom name,.list edges] => do return ⟨name,← edges.mapM edgeOf⟩
  | _ => none

def executionOf : SE → Option Execution
  | .list [.atom "execution",it,fn,tid,
      .list [.atom "events",.list es],
      .list [.atom "projected-events",.list ps],
      .list [.atom "relations",.list rs],
      .list [.atom "race-free",.atom race]] => do
    return ⟨← natural it,← natural fn,← (match tid with | .atom s => s.toInt? | _ => none),← es.mapM eventOf,← ps.mapM eventOf,
      ← rs.mapM relationOf,← if race == "true" then some true else if race == "false" then some false else none⟩
  | _ => none

def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 64*1024 then none else
    let some [.list (.atom "ordered-v1" :: .list [.atom "stage",.atom "generic-model-before-block"] ::
      .list [.atom "pin",.atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"] ::
      .list [.atom "function-key",fn] :: xs)] := readForms input.toUTF8.data.toList | none
    let k ← natural fn
    if xs.isEmpty || xs.length > 32 then none else
      return ⟨k,← xs.mapM executionOf⟩

def relation (e : Execution) (name : String) : Option Relation := e.relations.find? (·.name == name)

def ids (xs : List Event) : List Nat := xs.map Event.aid

def relationNames (e : Execution) : List String := e.relations.map Relation.name

def relationFamiliesOk (e : Execution) : Bool :=
  relationNames e == ["po","asw","rf","co"] &&
    (relationNames e).eraseDups == relationNames e

def agreesEnumerator (c : Capture) (r : Enumerator.Capture) : Bool :=
  c.functionKey == r.ast.functionKey && c.executions.length == r.iterations.length &&
    (c.executions.zip r.iterations).all fun (e,it) =>
      e.functionKey == c.functionKey && e.iteration == it.ordinal && relationFamiliesOk e

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Ordered
