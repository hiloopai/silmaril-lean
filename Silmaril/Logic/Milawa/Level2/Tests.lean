module

import Silmaril.Logic.Milawa.Level2.Thms
meta import Silmaril.Logic.Milawa.Level2.Checker.Defs

open Silmaril.Milawa

private def a : Formula := .pequal (.var "A") (.var "A")
private def b : Formula := .pequal (.var "B") (.var "B")

private def mp : Level1.Method := .ofName "BUILD.MODUS-PONENS"
private def rightExpansion : Level1.Method := .ofName "BUILD.RIGHT-EXPANSION"

private def axiomAppeal (f : Formula) : Level1.Appeal :=
  .node .axiom f [] .none

private def ctx : Context := { axioms := [a, .por (.pnot a) b] }

private def nested : Level1.Appeal :=
  .node rightExpansion (.por b a)
    [.node mp b [axiomAppeal a, axiomAppeal (.por (.pnot a) b)] .none] .none

#guard Level2.checkTree ctx nested
#guard match Level2.reduce ctx nested with
  | some witness => witness.checkTree ctx && decide (witness.claim = nested.claim)
  | none => false

#guard !(Level2.step ctx mp b [.por (.pnot a) b, a] .none)
#guard !(Level2.step ctx mp b [a, .por (.pnot b) b] .none)
#guard !(Level2.step ctx mp b [a, .por (.pnot a) b] (.substitution []))
#guard !(Level2.step ctx (.ofName "BUILD.LHS-CANCEL-NEG-NEG") a [.pnot (.pnot a)] .none)

private def supplied : Formula := .pequal (.call "F" (.cons (.var "B") .nil)) (.var "B")
private def expansionClaim : Formula := .por a supplied

#guard !(Level2.step ctx rightExpansion expansionClaim [a] .none)
#guard !(Level2.step { ctx with arities := [("F", 2)] } rightExpansion expansionClaim [a] .none)
#guard Level2.step { ctx with arities := [("F", 1)] } rightExpansion expansionClaim [a] .none
#guard Level2.step { ctx with arities := [("F", 1), ("F", 2)] } rightExpansion expansionClaim [a] .none
#guard !(Level2.step { ctx with arities := [("F", 2), ("F", 1)] } rightExpansion expansionClaim [a] .none)

#guard !(Level2.step ctx .theorem a [] .none)
#guard !(Level2.step { theorems := [a] } .axiom a [] .none)
#guard !(Level2.step ctx (.ofName "SKIP") a [] .none)

-- Discharge the proof-argument arity at its child, even when the local rule
-- would match the claim without that arity.
private def commute : Level1.Method := .ofName "BUILD.COMMUTE-OR"
private def badPremise : Formula := .por supplied a
private def badChildCtx : Context := { theorems := [badPremise] }

#guard Level2.step badChildCtx commute (.por a supplied) [badPremise] .none
#guard !(Level2.checkTree badChildCtx
  (.node commute (.por a supplied) [.node .theorem badPremise [] .none] .none))

#print axioms Level2.rules_certified
#print axioms Level2.rule_accepts_iff_source
#print axioms Level2.step_accepts_iff_source
#print axioms Level2.refinement
#print axioms Level2.level_contract
#print axioms Level2.check_sound
