module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Defs

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay Replay.Scoped

private def obj : SE := .atom "loaded"
private def i : SE := .atom "integer"
private def eqNode (s : SE) (l r : Nat) (x y : SE) : Node :=
  ⟨boolSort, eqKey s, [l,r], 3, eqTerm s x y⟩
private def nodes : Array Node := #[
  ⟨loadedSort, .atom "loaded", [], 1, obj⟩,
  ⟨intSort, .atom "integer", [], 1, i⟩,
  ⟨loadedSort, specifiedCtor, [1], 2, ctorTerm i⟩,
  eqNode loadedSort 2 0 (ctorTerm i) obj,
  ⟨boolSort, specifiedRecognizer, [0], 2, recognized obj⟩,
  ⟨boolSort, notKey, [4], 3, notTerm (recognized obj)⟩,
  ⟨boolSort, .atom "false", [], 1, falseTerm⟩]
private def p : LinkedPacket := ⟨⟨[], [], .atom "t"⟩, nodes, [3], 6⟩
private def a : Asserted.Projection := ⟨40, [⟨10,3,.slot 0⟩]⟩
private def rows : List Scoped.Row :=
  [⟨10,3,.core .asserted⟩, ⟨11,5,.hypothesis⟩, ⟨12,6,.specifiedConflict 11 10⟩, ⟨13,4,.dischargeOne 12⟩]
private def replay := Scoped.run p a nodes [] rows

#guard (replay.bind fun t => t.lookup 12).map Entry.context == some [(11,5)]
-- Local discharge removes the local hypothesis, not the installed binding.
#guard (replay.bind fun t => t.lookup 11).map Entry.sources == some []
#guard (replay.bind fun t => t.lookup 12).map Entry.sources == some [.slot 0]
#guard (replay.bind fun t => t.lookup 13).map Entry.sources == some [.slot 0]
#guard (replay.bind fun t => selectGoal p nodes t 13).isSome
#guard !(replay.bind fun t => selectGoal p nodes t 11).isSome
#guard !(replay.bind fun t => selectGoal p nodes t 12).isSome
#guard !(Scoped.run p a nodes [] (rows.set 3 ⟨13,4,.dischargeOne 11⟩)).isSome

-- Same sorted datatype, but not the specified constructor role.
private def unspecified : SE := .list [.atom "ctor", loadedKey, .atom "1"]
private def ctype : SE := .list [.atom "dt", .atom "x4374797065"]
private def other : SE := .list [loadedSort, unspecified, .list [.atom "ctype-value"]]
private def wrongCtor := ((nodes.set! 1 ⟨ctype, .atom "ctype-value", [], 1, .atom "ctype-value"⟩).set!
  2 ⟨loadedSort, unspecified, [1], 2, other⟩).set! 3 (eqNode loadedSort 2 0 other obj)
private def pWrongCtor := { p with nodes := wrongCtor }
#guard (Scoped.run pWrongCtor a wrongCtor [] (rows.take 2)).isSome
#guard !(Scoped.run pWrongCtor a wrongCtor [] rows).isSome

-- A Boolean entailment may reuse the opaque term from ref 5, but its local
-- context propagates even when the conclusion has exactly the same syntax.
private def viaBoolean := Scoped.run p a nodes [] (rows ++ [⟨14,5,.propositional [11]⟩])
#guard (viaBoolean.bind fun t => t.lookup 14).map Entry.context == some [(11,5)]
#guard !(viaBoolean.bind fun t => selectGoal p nodes t 14).isSome
#guard !(Scoped.run p a nodes [] (rows ++ [⟨14,5,.propositional []⟩])).isSome
#guard !(Scoped.run p a nodes [] (rows ++ [⟨14,4,.propositional [11]⟩])).isSome
-- Non-Bool terms cannot be quoted as independent Boolean atoms.
#guard !(Scoped.run p a nodes [] (rows ++ [⟨14,0,.propositional [10]⟩])).isSome

private def getterNodes := nodes ++ #[
  ⟨intSort, getIntKey, [0], 2, getIntTerm obj⟩,
  ⟨intSort, getIntKey, [2], 3, getIntTerm (ctorTerm i)⟩,
  eqNode intSort 8 7 (getIntTerm (ctorTerm i)) (getIntTerm obj),
  eqNode intSort 1 8 i (getIntTerm (ctorTerm i))]
private def getterRows : List Scoped.Row := [⟨14,10,.getIntReduce⟩, ⟨15,9,.getIntCongr 10⟩]
-- Exercise inheritance with a seeded local parent. The live cut has no local assumptions.
private def localGetter := Scoped.run p a getterNodes [(10, ⟨3,[(11,5)],[]⟩)] getterRows
private def globalGetter := Scoped.run p a getterNodes [] (⟨10,3,.core .asserted⟩ :: getterRows)
#guard (localGetter.bind fun t => t.lookup 15).map Entry.context == some [(11,5)]
#guard (localGetter.bind fun t => t.lookup 15).map Entry.sources == some []
#guard !(localGetter.bind fun t => selectGoal p getterNodes t 15).isSome
#guard (localGetter.bind fun t => selectGoal p getterNodes t 14).isSome
#guard (globalGetter.bind fun t => t.lookup 15).map Entry.sources == some [.slot 0]
#guard (globalGetter.bind fun t => selectGoal p getterNodes t 15).isSome
