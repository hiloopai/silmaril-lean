module

import Silmaril.Servers.Redis.Trace.Defs
meta import Silmaril.Servers.Redis.Trace.Defs
meta import Silmaril.Servers.Redis.Defs

open Silmaril.Servers.Redis

private def key : Key := [0, 255]
private def payload : Bytes := [7, 0]
private def initial : Store := Store.empty.write [] (some (.string [42]))

private def push : Invocation := ⟨10, 0, .lpush key [] [[255, 0]], 0, 5⟩
private def pop : Invocation := ⟨11, 0, .lpop key, 4, 8⟩
private def set : Invocation := ⟨20, 1, .set key payload, 1, 6⟩
private def get : Invocation := ⟨21, 1, .get key, 7, 9⟩
private def del : Invocation := ⟨30, 2, .del key [key], 2, 10⟩

private def history : History := [pop, set, del, push, get]
private def pushFirst : List Nat := [3, 0, 0, 1, 0]
private def deleteFirst : List Nat := [2, 1, 1, 0, 0]

private def observe (choices : List Nat) :
    Option (List (Nat × Reply) × List (Option Value)) :=
  (Trace.run initial history choices).map fun (log, final) =>
    (log.map (fun op => (op.id, op.resp)), [final key, final []])

example : observe pushFirst =
    some ([(10, .integer 2), (11, .bulk [255, 0]), (20, .ok), (21, .bulk payload),
      (30, .integer 1)], [none, some (.string [42])]) := by decide

example : observe deleteFirst =
    some ([(30, .integer 0), (20, .ok), (10, .error .wrongType), (11, .error .wrongType),
      (21, .bulk payload)], [some (.string payload), some (.string [42])]) := by decide

-- LPOP would overtake the pipelined LPUSH on the same client.
example : observe [0, 0, 0, 0, 0] = none := by decide

-- Client 1's GET would overtake client 0's LPUSH, which had already returned.
example : observe [1, 3, 0, 0, 0] = none := by decide

example : observe [5, 0, 0, 0, 0] = none := by decide
example : observe [3, 0, 0, 1] = none := by decide
example : observe (pushFirst ++ [0]) = none := by decide
example : (Trace.run initial [] []).isSome = true := by decide

example : (Trace.run initial [push, { pop with id := push.id }] [0, 0]).isNone = true := by decide
example : (Trace.run initial [push, { pop with invoked := push.returned }] [0, 0]).isNone =
    true := by decide
example : (Trace.run initial [{ push with returned := 0 }] [0]).isNone = true := by decide

public def main : IO Unit := do
  IO.println ("Each observation shows (occurrence ID, reply) pairs in server order, " ++
    "then lookups for [0, 255] and [].")
  for choices in [pushFirst, deleteFirst, [0, 0, 0, 0, 0]] do
    match observe choices with
    | some result => IO.println s!"{choices} => {repr result}"
    | none => IO.println s!"{choices} => rejected"
