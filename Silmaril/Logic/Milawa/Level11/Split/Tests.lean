module

import Silmaril.Logic.Milawa.Level11.Split.Thms

namespace Silmaril.Milawa.Level11.Split.Tests

open Level1 (Appeal Method)

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def d : Term := .var "D"
private def e : Term := .var "E"

-- Exercise the tactic layer independently of the pending clause builder.
private def sample : Construction :=
  fun _ clause =>
    if clause = [a] then ⟨true, [[b], [c]]⟩
    else if clause = [d] then ⟨true, []⟩
    else ⟨false, [clause]⟩

private def options : Options := ⟨false, 0, 1⟩
private def first : FirstExtras := ⟨options, 2⟩
private def all : AllExtras := ⟨options, [2, 0, 1]⟩

example : firstSourceOk sample first [[a], [e], [e]] [[b], [c], [e], [e]] = true := by decide
example : firstSourceOk sample first [[a], [e]] [[c], [b], [e]] = false := by decide
example : firstSourceOk sample { first with length := 3 } [[a], [e]] [[b], [c], [e]] =
    false := by decide
example : firstSourceOk sample first [[a], [e], [e]] [[b], [c], [e]] = false := by decide
example : firstSourceOk sample ⟨options, 0⟩ [[d], [e]] [[e]] = true := by decide
example : firstSourceOk sample ⟨options, 1⟩ [[e]] [[e]] = false := by decide
example : firstSourceOk sample ⟨options, 0⟩ [] [] = false := by decide

example : allSourceOk sample all [[a], [d], [e]] [[b], [c], [e]] = true := by decide
example : allSourceOk sample { all with lengths := [1, 1, 1] } [[a], [d], [e]] [[b], [c], [e]] =
    false := by decide
example : allSourceOk sample { all with lengths := [2, 1] } [[a], [d], [e]] [[b], [c], [e]] =
    false := by decide
example : allSourceOk sample ⟨options, []⟩ [] [] = false := by decide
example : allSourceOk sample ⟨options, [0]⟩ [[d]] [] = true := by decide

-- One group progressed. The other contributes its returned row, in place.
example : allSourceOk sample ⟨options, [1, 2]⟩ [[e], [a]] [[e], [b], [c]] =
    true := by decide

example : partition [2, 0, 1] [1, 2, 3] = [[1, 2], [], [3]] := by decide
example : progress options [a, b] [a, b] [[b, a]] [[b, a]] = false := by decide
example : progress options [a, b] [a, b] [[b, a]] [[a, b]] = true := by decide
example : progress { options with lift := true } [a] [b] [[b]] [[b]] = true := by decide

private def ctx : Context :=
  { axioms := [literal a, literal b, literal c, literal d, literal e], theorems := [literal e] }

private def leaf (m : Method) (t : Term) : Appeal := .node m (literal t) [] .none

private def build : Builder := fun clause children =>
  let claims := children.map Appeal.claim
  if clause = [a] && claims == [literal b, literal c] then some (leaf .axiom a)
  else if clause = [d] && children.isEmpty then some (leaf .axiom d)
  else if clause = [e] && claims == [literal e] then some (leaf .theorem e)
  else none

private def methods (proofs : List Appeal) : List Method :=
  proofs.map (fun | .node method .. => method)

private def firstOutput : Option (GoalVector ctx [[a], [e], [e]]) := do
  let children ← GoalVector.check ctx [[b], [c], [e], [e]]
    [leaf .axiom b, leaf .axiom c, leaf .theorem e, leaf .axiom e]
  compileFirst sample ctx first build [[a], [e], [e]] _ children

private def allOutput : Option (GoalVector ctx [[a], [d], [e]]) := do
  let children ← GoalVector.check ctx [[b], [c], [e]] [leaf .axiom b, leaf .axiom c, leaf .axiom e]
  compileAll sample ctx all build [[a], [d], [e]] _ children

-- The two equal tail conclusions have different witnesses.
example : (firstOutput.map fun vector => methods vector.proofs) =
    some [.axiom, .theorem, .axiom] := by decide
example : (allOutput.map fun vector => methods vector.proofs) =
    some [.axiom, .axiom, .theorem] := by decide

#print axioms first_iff
#print axioms all_iff
#print axioms partition_flatten
#print axioms partition_length_guard
#print axioms partition_matches
#print axioms first_complete
#print axioms all_complete

end Silmaril.Milawa.Level11.Split.Tests
