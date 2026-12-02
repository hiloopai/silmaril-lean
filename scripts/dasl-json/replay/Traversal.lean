module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Silmaril.Formats.Dasl.Defs

@[expose] public section

namespace DaslReplay

open Silmaril.Formats.Dasl

/-- Count each node of the projected DASL tree, including its containers. -/
def nodeCount (value : Value) : Nat :=
  match value with
  | .dict keys children => 1 + keys.attach.sum fun key => nodeCount (children key)
  | .list _ children => 1 + (List.ofFn fun i => nodeCount (children i)).sum
  | _ => 1
termination_by structural value

end DaslReplay
