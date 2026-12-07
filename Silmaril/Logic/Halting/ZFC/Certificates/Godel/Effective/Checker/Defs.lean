module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.BindingRules.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Defs

/-! # A numeric certificate checker

A query consists of the scope size, the raw certificate code, the encoded undischarged
context and the encoded goal. One step reads the certificate tag, checks the local rule
and the annotations that the native decoder reads at this node, and returns the queries
for the premises. Every premise query has a strictly smaller certificate code, so the
raw input code bounds the recursion.
-/

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

/-- Scope size, certificate code, encoded context and encoded goal. -/
abbrev CheckQuery := Nat × Nat × List Nat × Nat

/-- The formula code with the given tag and payload. -/
def formulaNode (tag payload : Nat) : Nat := 32 * payload + tag

/-- Check one inference and return its premise queries. Bottom has code one, negation
tag four, implication five, biconditional six, conjunction seven and disjunction eight. -/
def checkStep (query : CheckQuery) : Option (List CheckQuery) :=
  let n := query.1
  let cert := query.2.1
  let context := query.2.2.1
  let goal := query.2.2.2
  let tag := cert % 32
  let payload := cert / 32
  let f := payload.unpair
  let r := f.2.unpair
  let r2 := r.2.unpair
  let r3 := r2.2.unpair
  let g := (goal / 32).unpair
  if tag = 1 then
    if payload = 0 ∧ checkHypothesis n context goal = true then some [] else none
  else if tag = 2 then
    if checkAxiomCode n payload goal = true then some [] else none
  else if tag = 3 then
    if goal % 32 = 5 then some [(n, payload, g.1 :: context, g.2)] else none
  else if tag = 4 then
    if formulaWellScoped n f.1 = true then
      some [(n, r.1, context, formulaNode 5 (Nat.pair f.1 goal)), (n, r.2, context, f.1)]
    else none
  else if tag = 5 then
    some [(n, payload, context, 1)]
  else if tag = 6 then
    if goal % 32 = 4 then some [(n, payload, goal / 32 :: context, 1)] else none
  else if tag = 7 then
    if formulaWellScoped n f.1 = true ∧ goal = 1 then
      some [(n, r.1, context, formulaNode 4 f.1), (n, r.2, context, f.1)]
    else none
  else if tag = 8 then
    some [(n, payload, context, formulaNode 4 (formulaNode 4 goal))]
  else if tag = 9 then
    if goal % 32 = 7 then some [(n, f.1, context, g.1), (n, f.2, context, g.2)] else none
  else if tag = 10 then
    if formulaWellScoped n f.1 = true then
      some [(n, f.2, context, formulaNode 7 (Nat.pair goal f.1))]
    else none
  else if tag = 11 then
    if formulaWellScoped n f.1 = true then
      some [(n, f.2, context, formulaNode 7 (Nat.pair f.1 goal))]
    else none
  else if tag = 12 then
    if goal % 32 = 8 then some [(n, payload, context, g.1)] else none
  else if tag = 13 then
    if goal % 32 = 8 then some [(n, payload, context, g.2)] else none
  else if tag = 14 then
    if formulaWellScoped n f.1 = true ∧ formulaWellScoped n r.1 = true then
      some [(n, r2.1, context, formulaNode 8 (Nat.pair f.1 r.1)),
        (n, r3.1, f.1 :: context, goal), (n, r3.2, r.1 :: context, goal)]
    else none
  else if tag = 15 then
    if goal % 32 = 6 then
      some [(n, f.1, context, formulaNode 5 (Nat.pair g.1 g.2)),
        (n, f.2, context, formulaNode 5 (Nat.pair g.2 g.1))]
    else none
  else if tag = 16 then
    if goal % 32 = 5 then some [(n, payload, context, formulaNode 6 (Nat.pair g.1 g.2))] else none
  else if tag = 17 then
    if goal % 32 = 5 then some [(n, payload, context, formulaNode 6 (Nat.pair g.2 g.1))] else none
  else if tag = 18 then
    (allIntroPremise n context goal).map fun premise => [(n + 1, payload, premise.1, premise.2)]
  else if tag = 19 then
    if formulaWellScoped (n + 1) f.1 = true ∧ r.1 < n then
      (allElimPremise n f.1 r.1 goal).map fun premise => [(n, r.2, context, premise)]
    else none
  else if tag = 20 then
    if f.1 < n then
      (exIntroPremise n f.1 goal).map fun premise => [(n, f.2, context, premise)]
    else none
  else if tag = 21 then
    (exElimPremises n context f.1 goal).map fun premises =>
      [(n, r.1, context, premises.1), (n + 1, r.2, premises.2.1, premises.2.2)]
  else if tag = 22 then
    if checkReflexivity n payload goal = true then some [] else none
  else if tag = 23 then
    if formulaWellScoped (n + 1) f.1 = true ∧ r.1 < n ∧ r2.1 < n then
      (eqSubPremises n f.1 r.1 r2.1 goal).map fun premises =>
        [(n, r3.1, context, premises.1), (n, r3.2, context, premises.2)]
    else none
  else none

/-- Accept a query when its local step succeeds and every premise query is accepted.
Recursion follows only smaller certificate codes. -/
def checkQuery (query : CheckQuery) : Bool :=
  (checkStep query).any fun premises => premises.all fun premise =>
    if _h : premise.2.1 < query.2.1 then checkQuery premise else false
termination_by query.2.1

/-- The numeric refutation test: a closed certificate code for bottom. -/
def checkRefutationCode (code : Nat) : Bool :=
  checkQuery (0, code, [], 1)

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
