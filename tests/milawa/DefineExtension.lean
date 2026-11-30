module

import Silmaril.Logic.Milawa.Admission.Extension.Thms
import Silmaril.Logic.Milawa.Admission.Len.Thms
import Silmaril.Logic.Milawa.InitialTheory.Thms
import Silmaril.ProofFormats.Milawa.Admission.Defs
meta import Silmaril.Logic.Milawa.Admission.Extension.Defs
meta import Silmaril.Logic.Milawa.Admission.Len.Defs
meta import Silmaril.ProofFormats.Milawa.Admission.Defs

open Silmaril.Milawa Silmaril.Milawa.Admission

private def parseDefine (line : String) : Except String DefineEvent := do
  let .define event ← Wire.readObject line >>= Wire.decodeHistoryEvent
    | throw "expected DEFINE"
  return event

private def emptyState : State := ⟨{ arities := [], axioms := [] }, []⟩

#guard match parseDefine "(define f (x) ((lambda (y) y) x) 0 ())" with
  | .error _ => false
  | .ok event =>
    let fallback : Interpretation := fun _ _ => .nat 9
    match (Event.define event).admitNonrecursive emptyState fallback with
    | .error _ => false
    | .ok (next, update) =>
      next.context.arities == [("F", 1)] && next.context.axioms == [event.equation] &&
      update "F" [.nat 3] == .nat 3 && update "F" [] == .nat 9 && update "G" [.nat 3] == .nat 9

-- A reference in a stored formula can predate the active arity, including inside a lambda.
#guard match parseDefine "(define f (x) x 0 ())",
    Wire.readObject "(pequal* ((lambda (y) (f y)) x) x)" >>= Wire.decodeFormula with
  | .ok event, .ok prior =>
    let axioms := { emptyState with context := { emptyState.context with axioms := [prior] } }
    let thms := { emptyState with context := { emptyState.context with theorems := [prior] } }
    event.freshNonrecursive emptyState &&
      !event.freshNonrecursive axioms && !event.freshNonrecursive thms
  | _, _ => false

#guard ["(define f (x) ((lambda (y) (f y)) x) 0 ())",
  "(define f (x) ((lambda (y) y) (f x)) 0 ())",
  "(define cons (x y) x 0 ())", "(define ordp (x) x 0 ())", "(define ord< (x y) x 0 ())"].all
    fun line => match parseDefine line with
      | .ok event => !event.freshNonrecursive emptyState
      | .error _ => false

-- Header alone from pinned event 316. An empty proof list exercises the shape, and fails admission.
private def lenHeader : String :=
  "(DEFINE LEN (X) (IF (CONSP X) (+ 1 (LEN (CDR X))) 0) (RANK X) NIL \"Proofs/utilities/admit-len.proofs\")"

#guard match Wire.readStandaloneCommand lenHeader with
  | .ok (header, some "Proofs/utilities/admit-len.proofs") =>
    match Wire.decodeStandaloneHistoryEvent header (some .nil) with
    | .ok (.define event) =>
      Len.sourceShape event && event.obligations == Len.terminationFormulas &&
      !event.freshNonrecursive emptyState &&
      !Len.sourceShape { event with measure := .var "X" } &&
      match event.admit ⟨prefixContext, []⟩ with
      | .error "wrong ordered termination conclusions" => true
      | _ => false
    | _ => false
  | _ => false

#guard Len.value .nil == 0 && Len.value (.nat 4) == 0 &&
  Len.value (.cons (.nat 3) (.cons (.symbol "A") (.nat 7))) == 2

example (fallback : Interpretation) (x : Object) :
    InitialTheory.interpretation fallback "ORDP" [.nat x.rank] = .symbol "T" :=
  Len.rank_recognized (InitialTheory.ordinal_compatible fallback) (fun _ => rfl) x

#print axioms DefineEvent.assign_preserves_call
#print axioms DefineEvent.extend_preserves_formula
#print axioms DefineEvent.extend_preserves_prior_language
#print axioms DefineEvent.admit_fresh_nonrecursive
#print axioms Event.admitNonrecursive_sound
#print axioms Len.realizes
#print axioms Len.admit_valid
#print axioms Len.rank_recognized
#print axioms Len.rank_decreases
#print axioms Len.source_obligations
#print axioms Len.obligations_valid_of_rank
