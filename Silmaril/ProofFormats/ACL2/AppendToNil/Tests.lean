module

import Silmaril.ProofFormats.ACL2.AppendToNil.Thms

namespace Silmaril.ProofFormats.ACL2.AppendToNil.Tests

open Silmaril.Logic.ACL2
open Silmaril.Logic.ACL2.Structural (atomCase consCase cdrSubstitution)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

abbrev Tm := Term world.signature 1
abbrev Derivation (locals : List Tm) (t : Tm) := Structural.Proof world.theory locals t

def x : Tm := .var 0
def listAt (t : Tm) : Tm := .app trueSymbol (fun _ => t)
def goalAt (t : Tm) : Tm := (listAt t).implies (.equal (.app appendSymbol ![t, .nil]) t)

theorem targetExact : exportedTarget = Sentence.mk 1 (goalAt x) := rfl

example : (output.theoremAt theoremName) = some exportedTarget := rfl

section Rejection

example : (checkTarget (targetRecord (cl "TRUE-LISTP") (cl "NIL"))).isNone = true := by decide
example : (checkTarget (targetRecord (acl2 "TRUE-LISTP") (cl "T"))).isNone = true := by decide
example : checkProjection trueProjection (appendProjection (form [cl "CDR", acl2 "X"]) false) =
    false := by decide
example : checkProjection trueProjection (appendProjection (form [cl "CAR", acl2 "X"]) true) =
    false := by decide

-- Typed certificate failures are checked independently of the native metadata checks.
example (_base : Derivation [atomCase (0 : Fin 1)] (goalAt x))
    (_step : Derivation [consCase (0 : Fin 1), (goalAt x).subst (cdrSubstitution 0)] (goalAt x)) :
    True := by
  fail_if_success
    have bad : Derivation [] (goalAt x) := .cdrInduction 0 (goalAt x) _step _base
  fail_if_success
    have bad : Derivation [consCase (0 : Fin 1)] (listAt x) := .localHyp List.mem_cons_self
  fail_if_success
    have bad : Derivation [] (consCase (0 : Fin 1)) := .localHyp List.mem_cons_self
  fail_if_success
    have bad : Derivation [] (goalAt (.car x)) := .cdrInduction 0 (goalAt x) _base _step
  trivial

example (_base : Derivation [atomCase (0 : Fin 1)] (goalAt x))
    (_tampered : Derivation [consCase (0 : Fin 1), goalAt (.car x)] (goalAt x)) : True := by
  fail_if_success
    have bad : Derivation [] (goalAt x) := .cdrInduction 0 (goalAt x) _base _tampered
  trivial

example (_hyp : Derivation [listAt x] (listAt x)) : True := by
  fail_if_success
    have bad : Derivation [] (listAt (.cdr x)) := .specialize (fun _ : Fin 1 => .cdr x) _hyp
  trivial

example : cdrSubstitution (0 : Fin 2) 1 = (.var 1 : Term world.signature 2) := rfl

end Rejection

#print axioms Structural.objectLaws
#print axioms Structural.Proof.sound
#print axioms Structural.piSound
#print axioms targetExact
#print axioms rightIdentity
#print axioms piConsequence
#print axioms standardHolds

end Silmaril.ProofFormats.ACL2.AppendToNil.Tests
