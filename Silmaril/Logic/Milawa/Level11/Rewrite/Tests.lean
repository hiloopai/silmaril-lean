module

import Silmaril.Logic.Milawa.Level11.Rewrite.Live.Thms

namespace Silmaril.Milawa.Level11.Rewrite.Tests

open Level1 (Appeal)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def a : Formula := .pequal x y
private def b : Formula := .pequal x z
private def ca : Term := Level10.binary "EQUAL" x y
private def cb : Term := Level10.binary "EQUAL" x z
private def aClause : Clause := [ca]
private def bClause : Clause := [cb]

private def axiomOf (claim : Formula) : Appeal := .node .axiom claim [] .none
private def theoremOf (claim : Formula) : Appeal := .node .theorem claim [] .none

private def env : Context where
  arities := [("EQUAL", 2)]
  axioms := [Level10.equalWhenDiff, literal ca, literal cb, literal y, literal x]
  theorems := [literal ca]

private def closed : PlanView := .progressed [x] none [a]
private def withPrime : PlanView := .progressed [z] (some aClause) [a, b]
private def failed : PlanView := .failed [y]
private def plans : List PlanView := [withPrime, failed, closed]

example : crewriteFirstProjectionOk .atomic closed [[x], aClause] [aClause, aClause] = true :=
  by decide
example : crewriteFirstProjectionOk .atomic closed [[x], [y]] [aClause, [y]] = false := by decide
example : crewriteFirstProjectionOk .atomic failed [[y]] [[y]] = false := by decide
example : crewriteFirstProjectionOk .atomic withPrime [[z], [y]]
    [aClause, [y], aClause, bClause] = true := by decide
example : crewriteFirstProjectionOk .atomic (.progressed [x] none [.pnot a]) [[x]] [] = false :=
  by decide
example : forcedAll plans = [b, a] := by decide
example : crewriteAllProjectionOk .atomic plans [[z], [y], [x]]
    [aClause, [y], bClause, aClause] = true := by decide
example : crewriteAllProjectionOk .atomic plans [[z], [y], [x]]
    [aClause, [y], aClause, bClause] = false := by decide
example : crewriteAllProjectionOk .atomic [failed] [[y]] [[y]] = false := by decide

private def closedParts (ctx : Context) :
    Option (PlanInput ctx closed × GoalVector ctx [aClause]) := do
  let input ← GoalVector.check ctx (closed.prime.toList ++ [aClause, aClause])
    [theoremOf (literal ca), axiomOf (literal ca)]
  prepareCrewriteFirst .atomic closed [aClause] [aClause] input

private def methods (proofs : List Appeal) : List Level1.Method :=
  proofs.map fun (.node method _ _ _) => method

private def closedOutput : Option (List Level1.Method × List Formula) := do
  let (row, tail) ← closedParts env
  let assigned ← row.bind
  if assigned.residual.isSome then none else
    some (methods tail.proofs, assigned.forced.map Appeal.claim)

-- Identical clause claims in two positions have different appeal trees.
-- The untouched proof is the theorem leaf while the forced proof comes from the axiom leaf.
example : closedOutput = some ([.theorem], [a]) := by decide
example : (closedParts { env with axioms := [literal ca] }).isSome = false := by decide

private def allOutput : Option (List (Option Formula × List Formula)) := do
  let input ← GoalVector.check env (residuals plans ++ [bClause, aClause])
    [theoremOf (literal ca), axiomOf (literal y), axiomOf (literal cb), axiomOf (literal ca)]
  let .cons first (.cons middle (.cons last .nil)) ← prepareCrewriteAll .atomic plans [bClause, aClause] input
    | none
  let first ← first.bind
  let middle ← middle.bind
  let last ← last.bind
  return [first, middle, last].map fun row =>
    (row.residual.map Appeal.claim, row.forced.map Appeal.claim)

-- A closed plan consumes no residual. A failed plan consumes its original clause.
-- The global B,A vector becomes A,B for the first row and A for the last.
example : allOutput = some [(some (literal ca), [a, b]), (some (literal y), []), (none, [a])] :=
  by decide

example : urewriteFirstProjectionOk aClause [[x], aClause] [aClause, aClause] = true := by decide
example : urewriteFirstProjectionOk aClause [[x], aClause] [aClause, [y]] = false := by decide
example : urewriteAllProjectionOk [aClause, [y]] [[x], [z]] [aClause, [y]] = true := by decide
example : urewriteAllProjectionOk [aClause] [[x], [z]] [aClause] = false := by decide

private def urewriteProofs : Option (List Level1.Method) := do
  let input ← GoalVector.check env [aClause, aClause]
    [theoremOf (literal ca), axiomOf (literal ca)]
  return methods (partitionUrewriteAll [[x], [z]] [aClause, aClause] rfl input).residualProofs

example : urewriteProofs = some [.theorem, .axiom] := by decide

private def nested : Formula := .pnot (.por a (.pnot b))
private def nestedClause : Clause := forcedClause nested
private def nestedClaim : Formula := literal (compileFormula nested)

private def formulaCtx : Context where
  arities := [("IF", 3), ("EQUAL", 2)]
  axioms := [nestedClaim, literal ca, literal y] ++
    (Bridge.formulaSources.filter (fun s => s.method == .axiom)).map Bridge.Source.formula
  theorems := nestedClaim ::
    (Bridge.formulaSources.filter (fun s => s.method == .theorem)).map Bridge.Source.formula

example : forcedClauses [nested, a, nested] =
    [[ifTerm (ifTerm ca trueTerm (ifTerm cb nilTerm trueTerm)) nilTerm trueTerm],
      aClause, [ifTerm (ifTerm ca trueTerm (ifTerm cb nilTerm trueTerm)) nilTerm trueTerm]] :=
  by decide

example : Bridge.formulaEnvOk formulaCtx = true := by decide
example : Bridge.useEnvOk formulaCtx = false := by decide

example : (lowerForcedList formulaCtx [nested, a, nested]
    [axiomOf nestedClaim, axiomOf (literal ca), theoremOf nestedClaim]).map
    (List.map Appeal.claim) = some [nested, a, nested] := by decide

example : lowerForcedList formulaCtx [nested, a]
    [axiomOf (literal ca), axiomOf nestedClaim] = none := by decide

example : lowerForcedList { formulaCtx with theorems := [nestedClaim] } [nested]
    [theoremOf nestedClaim] = none := by decide

example : (lowerForcedList env [] []).map List.length = some 0 := by decide

private def firstGeneral : PlanView := .progressed [z] (some aClause) [nested, a]
private def allGeneral : List PlanView := [firstGeneral, failed, .progressed [x] none [nested]]

private def generalFirstOutput : Option (List Level1.Method × List Formula) := do
  let input ← GoalVector.check formulaCtx
    (firstGeneral.prime.toList ++ [nestedClause] ++ forcedClauses firstGeneral.forced)
    [axiomOf (literal ca), theoremOf nestedClaim, axiomOf nestedClaim, axiomOf (literal ca)]
  let (row, tail) ← prepareGeneralCrewriteFirst firstGeneral [nestedClause] input
  return (methods tail.proofs, row.forced.proofs.map Appeal.claim)

example : generalFirstOutput = some ([.theorem], [nested, a]) := by decide

private def generalAllOutput : Option (List Formula × List (Option Formula × List Formula)) := do
  let input ← GoalVector.check formulaCtx (residuals allGeneral ++ forcedClauses (forcedAll allGeneral))
    [axiomOf (literal ca), axiomOf (literal y), axiomOf (literal ca), theoremOf nestedClaim]
  let prepared ← prepareGeneralCrewriteAll allGeneral input
  let .cons first (.cons middle (.cons last .nil)) := prepared.rows
  let first ← first.bind
  let middle ← middle.bind
  let last ← last.bind
  return (prepared.pool.proofs.map Appeal.claim,
    [first, middle, last].map fun row => (row.residual.map Appeal.claim, row.forced.map Appeal.claim))

example : generalAllOutput =
    some ([a, nested], [(some (literal ca), [nested, a]), (some (literal y), []), (none, [nested])]) :=
  by decide

private def tuple (xs : List Object) : Object := xs.foldr .cons .nil
private def fast (index : Nat) : Object :=
  tuple [.symbol "DUP", .truth, .nat index, .nat 42]
private def slow : Object := tuple [.symbol "DUP", .nil, .nat 7, .nat 42]
private def leftTheory : Theory := .node "LEFT" .empty .empty []
private def rightTheory : Theory := .node "RIGHT" .empty .empty []
private def worlds : List World :=
  [{ index := 7, urwn := 3, theories := [("DUP", leftTheory), ("DUP", rightTheory), ("RIGHT", rightTheory)] },
    { index := 7, urwn := 4, theories := [("DUP", rightTheory)] }]

private def leading : Theory → Option String
  | .empty => none
  | .node name .. => some name

private def selectedUrewrite (raw : Object) : Option (Nat × Option String × UrewriteMode) := do
  let request ← UrewriteRequest.resolve env worlds raw
  return (request.live.world.urwn, leading request.theory, request.extras.mode)

example : selectedUrewrite (fast 7) = some (3, some "LEFT", .fast) := by decide
example : selectedUrewrite slow = some (3, some "LEFT", .slow (.nat 42)) := by decide
example : selectedUrewrite (fast 8) = none := by decide
example : selectedUrewrite (tuple [.nat 1, .truth, .nat 7, .nil]) =
    some (3, none, .fast) := by decide
example : selectedUrewrite (tuple [.symbol "MISSING", .truth, .nat 7, .nil]) =
    some (3, none, .fast) := by decide
example : selectedUrewrite (tuple [.symbol "DUP", .nat 1, .nat 7, .nil]) = none := by decide
example : selectedUrewrite (tuple [.symbol "DUP", .truth, .nat 7]) = none := by decide
example : (UrewriteRequest.resolve env (worlds ++ [{ index := 8, noexec := ["NIL"] }])
    (fast 7)).isSome = false := by decide
example : UrewriteMode.fast.storedOk (some (.nat 43)) = true := by decide
example : (UrewriteMode.slow (.nat 42)).storedOk (some (.nat 43)) = false := by decide
example : (UrewriteMode.slow (.nat 42)).storedOk (some (.nat 42)) = true := by decide

private def failedRaw : Object := tuple [.symbol "FAIL", .nat 1]
private def fastRaw : Object := tuple [.symbol "FAST", .nat 1, .nil, .symbol "DUP", .nil, .nil]
private def slowRaw : Object :=
  tuple [.symbol "SLOW", .nat 1, .nil, .symbol "RIGHT", .nil, tuple [.nat 2]]

private def firstTheory (raw : Object) : Option (Option String) := do
  let request ← resolveCrewriteFirst env worlds raw
  return (request.records.theory request.live).bind leading

private def planTheories (raw : Object) : Option (List (Option String)) := do
  let request ← resolveCrewriteAll env worlds raw
  return request.records.map fun record => (record.theory request.live).bind leading

-- Only FIRST ignores a trailing outer atom. ALL retains plan order and its
-- plan-list recognizer follows the cons spine through a dotted list.
private def dottedFirst : Object := .cons (.nat 7) (.cons fastRaw (.nat 9))
example : firstTheory dottedFirst = some (some "LEFT") := by decide
example : planTheories dottedFirst = none := by decide
example : planTheories (tuple [.nat 7, .cons slowRaw (.cons failedRaw (.cons fastRaw (.nat 9)))]) =
    some [some "RIGHT", none, some "LEFT"] := by decide
example : (CrewriteRecord.project (tuple [.symbol "FAST", .nat 1, .nil, .nil, .nil,
    tuple [.nat 2]])).isSome = false := by decide

#print axioms compileFormula_arity
#print axioms proveForced
#print axioms proveForcedList
#print axioms lowerForcedList_complete
#print axioms LiveWorld.checked
#print axioms LiveWorld.theory_checked
#print axioms urewriteFirstProjection_iff
#print axioms urewriteAllProjection_iff
#print axioms crewriteFirstGeneralProjection_iff
#print axioms crewriteAllGeneralProjection_iff
#print axioms prepareGeneralCrewriteFirst_complete
#print axioms prepareGeneralCrewriteAll_complete
#print axioms GoalVector.split_join_proofs
#print axioms crewriteFirstProjection_iff
#print axioms crewriteAllProjection_iff
#print axioms partitionFirst_proofs
#print axioms prepareCrewriteFirst_untouched
#print axioms rebuildFirst_tail
#print axioms planInput_bind_complete
#print axioms routePlans_complete
#print axioms prepareCrewriteAll_complete
#print axioms partitionUrewriteAll_ordered
#print axioms Level10.lowerAtomicForcedList_spec

end Silmaril.Milawa.Level11.Rewrite.Tests
