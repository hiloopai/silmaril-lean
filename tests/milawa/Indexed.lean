module

import Silmaril.Logic.Milawa.Indexed.Thms
meta import Silmaril.Logic.Milawa.Indexed.Defs

open Silmaril.Milawa Silmaril.Milawa.Admission

private def f : Formula :=
  let term := Term.call "F" (.ofList [.var "X"])
  .pequal term term

private def cite : Appeal := .node .theorem f [] none

-- The first arity wins, and theorem membership is still taken from the checking context.
private def context : Context :=
  { arities := [("F", 1), ("F", 0)], axioms := [], theorems := [f] }

#guard cite.checkIndexed context
#guard !cite.checkIndexed { context with arities := context.arities.reverse }
#guard !cite.checkIndexed { context with theorems := [] }

private def definition : DefineEvent :=
  let x := Object.symbol "X"
  let raw := Object.cons (.symbol "F") (.cons (.cons (.symbol "F") (.cons x .nil)) .nil)
  let body := Term.call "F" (.ofList [.call "F" (.ofList [.var "X"])])
  ⟨"F", ["X"], raw, body, .call "RANK" (.ofList [.var "X"]), []⟩

private def proofBearing : DefineEvent :=
  { definition with appeals := definition.obligations.map fun claim => .node .axiom claim [] none }

-- Some obligations mention F, whose arity must come from the prepared context.
private def prior : State :=
  ⟨{ arities := [("RANK", 1), ("ORDP", 1), ("ORD<", 2)], axioms := definition.obligations }, []⟩

#guard !Appeal.checkListIndexed prior.context proofBearing.appeals
#guard match (Event.define proofBearing).admitIndexed prior with
  | .ok next => next.context.arities == ("F", 1) :: prior.context.arities &&
      next.context.axioms == definition.equation :: prior.context.axioms
  | .error _ => false

#guard match (Event.define { proofBearing with appeals := proofBearing.appeals.reverse }).admitIndexed prior with
  | .error "wrong ordered termination conclusions" => true
  | _ => false

#print axioms indexedArity_eq
#print axioms Appeal.checkIndexed_eq
#print axioms Appeal.checkListIndexed_eq
#print axioms Event.admitIndexed_eq
#print axioms Event.replayIndexed_eq
