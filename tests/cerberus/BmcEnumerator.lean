module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision (wireName)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton
open Enumerator

private def captured := Enumerator.decode (include_str "fixtures/global-reader-branch-enumerator-v1.sexp")
private def cat := CatSource.decode (include_str "fixtures/global-reader-branch-cat-source-v1.sexp")

#guard (do let c ← captured; let a ← cat; pure (check c && agreesCat c a)) == some true

private def summary : Option (Nat × Nat × Nat × Nat × Int × Status) := do
  let c ← captured
  let [i] := c.iterations | none
  return (i.assertionsChecked,i.payloadsChecked,i.readoutsCompared,i.neededCompletion,i.signedResult,c.terminal)

#guard summary == some (1315,0,199,0,23,.unsat)

private def changed (f : Capture → Capture) : Option Bool := captured.map (check ∘ f)
private def changeFirst (f : Iteration → Iteration) (c : Capture) : Capture :=
  {c with iterations := c.iterations.take 1 |>.map f}

#guard changed (fun c => {c with slots := c.slots.drop 1}) == some false
#guard changed (fun c => {c with slots := c.slots.map (fun s =>
  if s.ordinal == 2 then {s with root := 4} else s)}) == some false
#guard changed (fun c => {c with memory := {c.memory with cat := c.memory.cat.map (fun s =>
  if s.key == "coh" then {s with ordinal := s.ordinal + 1} else s)}}) == some false
#guard changed (fun c => {c with ret := {c.ret with simplified := c.ret.simplified.reverse}}) == some false
#guard changed (changeFirst (fun i => {i with source := i.extracted})) == some false
#guard changed (changeFirst (fun i => {i with extracted := i.source})) == some false
#guard changed (changeFirst (fun i => {i with signedResult := 31})) == some false
#guard changed (changeFirst (fun i => {i with assertionsChecked := i.assertionsChecked - 1})) == some false
#guard changed (changeFirst (fun i => {i with payloadsChecked := 1})) == some false
#guard changed (changeFirst (fun i => {i with blocker := i.blockInput})) == some false

-- A stale block cannot be passed off as the next snapshot or reinstalled
-- with the same AST identity as if it were a fresh, satisfiable execution.
#guard changed (fun c => {c with iterations := c.iterations ++ (c.iterations.map fun i =>
  {i with
    ordinal := 1
    beforeBlock := i.beforeBlock ++ [i.blockInput.identity]
    assertionsChecked := i.assertionsChecked + 1})}) == some false
#guard changed (fun c => {c with iterations := c.iterations ++ (c.iterations.map fun i =>
  {i with
    ordinal := 1
    beforeBlock := i.beforeBlock ++ [i.blocker.identity]
    assertionsChecked := i.assertionsChecked + 1})}) == some false

-- Status is retained separately, not used as proof of coverage.
#guard changed (fun c => {c with terminal := .unknown}) == some true

#eval show IO Unit from do
  let some c := captured | throw (IO.userError "enumerator receipt")
  let [i] := c.iterations | throw (IO.userError "expected exactly one recorded model")
  let some a := Admission.decode (include_str "fixtures/global-reader-branch-admission-v1.sexp") |
    throw (IO.userError "admission slice")
  let [s] := a.slices | throw (IO.userError "expected exactly one table slice")
  let some table := Admission.certifiedTable s | throw (IO.userError "portable table")
  let some l := BlockTransition.layout c.ast i | throw (IO.userError "installed blocker layout")
  unless l.factors.length == 10 &&
      l.factors.all (fun r => BlockTransition.factor c.ast table r == some true) &&
      Admission.strict [] c.ast i.blocker.term == none do
    throw (IO.userError "factor inventory or missing-read behavior")
  -- Counterfactual negative control for the evaluator, NOT a solver model or
  -- an additional receipt. Drop one true guard, keeping the actual AST fixed.
  let changed := table.map fun (k,v) =>
    if k.name == wireName "guard!162" && k.args == Admission.eventVec 2 then
      (k, Admission.Observation.value (.bool false)) else (k,v)
  if ho : Admission.strict table c.ast i.blocker.term = some (.bool false) then
    if hn : Admission.strict changed c.ast i.blocker.term = some (.bool true) then
      have _transition := BlockTransition.changes_factor l table changed ho hn
      pure ()
    else throw (IO.userError "dropping a true guard did not satisfy the blocker")
  else throw (IO.userError "original table satisfied its own blocker")
