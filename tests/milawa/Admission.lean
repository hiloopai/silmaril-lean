module

import Silmaril.Logic.Milawa.Admission.Thms
import Silmaril.ProofFormats.Milawa.Admission.Defs
meta import Silmaril.ProofFormats.Milawa.Admission.Defs

open Silmaril.Milawa Silmaril.Milawa.Admission

private def parse (text : String) : Except String Event :=
  Wire.readObject text >>= Wire.decodeHistoryEvent

private def reject {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def emptyState : State := ⟨prefixContext, []⟩

private def admitText (text : String) (state : State) : Except String State :=
  parse text >>= (·.admit state)

#guard ["(define f (x) x 0)", "(define f (x) x 0 () more)", "(define f (x . y) x 0 ())",
  "(define f (x) (quote 1 2) 0 ())", "(define f (x) (if t x ()) 0 (() . bad))",
  "(skolem witness x (y . z) (equal x y))", "(skolem witness x (y) x ())",
  "(switch level2.proofp)", "(verify x (pequal* x x) \"alien.proof\")"].all
    (fun text => reject (parse text))

#guard ["(define cons (x y) x 0 ())", "(define f (x x) x 0 ())",
  "(define f (t) t 0 ())", "(define f (x) y 0 ())", "(define f (x) x y ())",
  "(define f (x) (car x x) 0 ())", "(define f (x) x (missing x) ())",
  "(define f (x) (f x) 0 ())", "(skolem witness x (x) x)",
  "(skolem witness x (y) z)", "(skolem witness x (y) (witness y))",
  "(skolem witness x (y) (car x y))"].all (fun text => reject (admitText text emptyState))

private def rawNot : Object :=
  .cons (.symbol "IF") (.cons (.symbol "X") (.cons .nil (.cons (.symbol "T") .nil)))

private def protectedState : State :=
  { emptyState with definitions := [("NOT", .function ["X"] rawNot), ("ERROR", .reserved)] }

#guard match admitText "(define not (x) (if x nil t) 0 ())" protectedState with
  | .error _ => false
  | .ok next => next.context.arities.lookup "NOT" == some 1 &&
      next.definitions == protectedState.definitions && next.context.axioms.length == 4

#guard ["(define not (x) (if x 'nil t) 0 ())", "(define not (z) (if z nil t) 0 ())",
  "(define error () nil 0 ())"].all (fun text => reject (admitText text protectedState))

private def verifyF : String :=
  "(verify f-equation (pequal* (f x) x) (axiom (pequal* (f x) x)))"

private def invokeTheorem : String :=
  "(verify f-theorem (pequal* (f x) x) (theorem (pequal* (f x) x)))"

#guard reject (admitText verifyF emptyState)

#guard match admitText "(define f (x) x 0 ())" emptyState with
  | .error _ => false
  | .ok next =>
    reject (admitText invokeTheorem next) &&
    reject (admitText "(define f (x y) x 0 ())" next) &&
    reject (admitText "(skolem f w (x) w)" next) &&
    match admitText verifyF next >>= admitText invokeTheorem with
    | .error _ => false
    | .ok final => final.context.theorems.length == 1 && next.definitions == final.definitions

private def recursive : Except String DefineEvent := do
  let .define event ← parse "(define f (x) (if (natp x) ((lambda (y) (f y)) '0) (f '1)) x ())"
    | throw "expected DEFINE"
  return event

private def expected : Except String (List Formula) :=
  Wire.readObject "((pequal* (ordp x) 't)
                     (por* (pequal* (ord< '0 x) 't) (pequal* (natp x) 'nil))
                     (por* (pequal* (ord< '1 x) 't) (pequal* (not (natp x)) 'nil)))"
    >>= Wire.decodeFormulas

#guard match recursive, expected with
  | .ok event, .ok expected => event.obligations == expected
  | _, _ => false

-- The synthetic prior axioms here exercise exact proof membership. Semantic validity
-- of such a fixture theory would be a separate assumption.
#guard match recursive, expected with
  | .ok event, .ok expected =>
    let context := { prefixContext with arities := ("NOT", 1) :: prefixContext.arities
                                        axioms := expected ++ prefixContext.axioms }
    let state := { emptyState with context }
    let proofs := expected.map (fun f => Appeal.node .axiom f [] none)
    let accepted := { event with appeals := proofs }
    !reject (accepted.admit state) &&
      reject ({ event with appeals := proofs.reverse }.admit state) &&
      reject ({ event with appeals := proofs.dropLast }.admit state) &&
      reject ({ event with appeals := proofs ++ proofs }.admit state) &&
      reject (accepted.admit { state with context := { context with axioms := [] } }) &&
      reject ({ event with body := .var "X" }.admit state)
  | _, _ => false

#guard match parse "(skolem witness x (y) (equal x y))",
    Wire.readObject "(por* (pequal* (equal x y) 'nil)
                    (pnot* (pequal* ((lambda (x y) (equal x y)) (witness y) y) 'nil)))"
      >>= Wire.decodeFormula with
  | .ok (.skolem event), .ok expected => event.witnessAxiom == expected &&
    (match event.admit emptyState with
      | .ok next => next.context.arities.lookup "WITNESS" == some 1 &&
        next.context.axioms.head? == some expected &&
        reject (admitText "(skolem witness x (y) (equal y x))" next)
      | .error _ => false)
  | _, _ => false

#guard match Wire.readStandaloneCommand "(define f (x) x 0 t \"Proofs/f.proof\")" with
  | .ok (header, some path) => path == "Proofs/f.proof" &&
    !reject (Wire.decodeStandaloneHistoryEvent header (some .nil)) &&
    reject (Wire.decodeStandaloneHistoryEvent header none)
  | _ => false

#guard match Wire.readStandaloneCommand "(define f (x) x 0 inline \"Proofs/f.proof\")" with
  | .ok (header, some _) => reject (Wire.decodeStandaloneHistoryEvent header (some .nil))
  | _ => false

#guard reject (Wire.readStandaloneCommand "(verify x (pequal* x x) \"Proofs/x.proof\" trailing)")

#guard match Wire.readObject "(let ((y (second z))) (list z x y))" >>= translateTerm,
    Wire.readObject "((lambda (x z y) (cons z (cons x (cons y 'nil)))) x z (car (cdr z)))"
      >>= Wire.decodeTerm with
  | .ok translated, .ok expected => translated == expected
  | _, _ => false

#print axioms DefineEvent.obligations_valid
#print axioms Event.admit_valid

#guard match Wire.readObject "(error '(witness x (y) (equal x y)))" with
  | .error _ => false
  | .ok stub =>
    let preinstalled := { emptyState with definitions := [("WITNESS", .function ["Y"] stub)] }
    match admitText "(skolem witness x (y) (equal x y))" preinstalled with
    | .error _ => false
    | .ok next => next.definitions == preinstalled.definitions &&
      next.context.arities.lookup "WITNESS" == some 1 &&
      reject (admitText "(skolem witness x (y) (equal y x))" preinstalled)
