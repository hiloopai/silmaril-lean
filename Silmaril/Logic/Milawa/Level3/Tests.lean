module

import Silmaril.Logic.Milawa.Level3.Thms
meta import Silmaril.Logic.Milawa.Level3.Checker.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Level3

private def fixtureContext : Context :=
  { axioms := requiredAxioms, theorems := requiredTheorems, arities := requiredArities }

private def literal (name : String) : Formula :=
  .pequal (.var name) (.var name)

private def environment : Fixed.Env :=
  ⟨fun name => .quote (.symbol name), literal⟩

private def leaf (f : Formula) : Appeal :=
  .node .theorem f [] .none

private def checks (tag : String) (claim : Formula) (premises : List Formula)
    (extras : Extras := .none) : Bool :=
  let ctx := { fixtureContext with theorems := premises ++ fixtureContext.theorems }
  (level.check ctx (.node (.ofName tag) claim (premises.map leaf) extras)).isSome

private def fixedExample (s : Fixed.Schema) : Bool :=
  checks s.name (s.result.eval environment) (s.premises.map (Fixed.FormulaPattern.eval environment))

#guard dispatcher.length == 56
#guard dispatcher.eraseDups == dispatcher
#guard dispatcher.all (fun tag => (Variadic.ofName tag).isSome || (fixedRuleFor tag).isSome)
#guard (Fixed.schemas.filter (fun s => dispatcher.contains s.name)).length == 52
#guard (Fixed.schemas.filter (fun s => dispatcher.contains s.name)).all fixedExample
#guard (fixedRuleFor "BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL-LEMMA-1").isNone

#guard checkContext fixtureContext
#guard (List.range requiredAxioms.length).all (fun i =>
  !checkContext { fixtureContext with axioms := requiredAxioms.eraseIdx i })
#guard (List.range requiredTheorems.length).all (fun i =>
  !checkContext { fixtureContext with theorems := requiredTheorems.eraseIdx i })
#guard (List.range requiredArities.length).all (fun i =>
  !checkContext { fixtureContext with arities := requiredArities.eraseIdx i })
#guard !(checkContext { fixtureContext with arities := ("NOT", 2) :: requiredArities })
#guard checkContext { fixtureContext with arities := requiredArities ++ [("NOT", 2)] }

private def a : Formula := literal "A"
private def b : Formula := literal "B"
private def c : Formula := literal "C"

#guard checks "BUILD.MODUS-PONENS-LIST" c [.por (.pnot a) (.por (.pnot b) c), a, b]
#guard checks "BUILD.MODUS-PONENS-LIST" c [c]
#guard !(checks "BUILD.MODUS-PONENS-LIST" c [.por (.pnot a) (.por (.pnot b) c), b, a])
#guard checks "BUILD.DISJOINED-MODUS-PONENS-LIST" (.por a c)
  [.por a (.por (.pnot b) c), .por a b]
#guard !(checks "BUILD.DISJOINED-MODUS-PONENS-LIST" (.por a c)
  [.por a (.por (.pnot b) c), .por c b])
#guard checks "BUILD.GENERIC-SUBSET" (.por b (.por a b)) [.por a a]
  (.subset [a, a] [b, a, b])
#guard !(checks "BUILD.GENERIC-SUBSET" c [a] (.subset [a] [c]))
#guard checks "BUILD.MULTI-ASSOC-EXPANSION" (.por (.por b (.por a b)) c)
  [.por a c] (.formulas [b, a, b])
#guard !(checks "BUILD.MULTI-ASSOC-EXPANSION" (.por (.por b a) c)
  [.por a c] (.subset [b, a] []))

-- A fallback step still checks its children with the active checker.
private def mixed : Appeal :=
  .node (.ofName "BUILD.RIGHT-EXPANSION") (.por a b)
    [.node (.ofName "BUILD.REFLEXIVITY") a [] .none] .none

#guard (level.check fixtureContext mixed).isSome
#guard (level.check {} mixed).isNone
#guard (checkTree { fixtureContext with theorems := [] } mixed)

-- Pequal from equal has no term supplied by the appeal. The local shape checks
-- independently of the standalone wrapper and the child's proof.
private def equalityCall : Formula :=
  .pequal (.call "EQUAL" (.ofList [.var "A", .var "A"])) (.quote .truth)
#guard step {} (.ofName "BUILD.PEQUAL-FROM-EQUAL") a [equalityCall] .none
#guard !(step {} (.ofName "BUILD.PEQUAL-FROM-EQUAL") a [equalityCall] (.inherited (.substitution [])))

#print axioms Level3.checkContext_iff
#print axioms Level3.step_iff_source
#print axioms Level3.accepts_iff_source
#print axioms Level3.step_derives
#print axioms Level3.checked_witness
#print axioms Level3.check_sound
