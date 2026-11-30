module

import Silmaril.Logic.Milawa.ACL2.Thms
import Silmaril.ProofFormats.Milawa.Defs
meta import Silmaril.ProofFormats.Milawa.Defs
meta import Silmaril.Logic.Milawa.ACL2.Defs

open Silmaril.Milawa Silmaril.Milawa.ACL2Bridge
open Silmaril.Logic
open CategoryTheory

private def scope : Scope := ⟨["X", "Y", "Z"], by decide⟩
private def empty := ACL2.Signature.empty
private def withF := empty.add (callName "F") 1
private def withForeignF := empty.add ⟨"ACL2", "F"⟩ 1
private def fx := Term.call "F" (.cons (.var "X") .nil)
private def reflX := Formula.pequal (.var "X") (.var "X")
private def axiomRefl := Appeal.node .axiom reflX [] none
private def consQuote := Object.cons (.symbol "T") (Object.cons Object.nil Object.nil)

example : (checkTerm withF scope fx).isSome = true := by decide
example : (checkTerm empty scope fx).isNone = true := by decide
example : (checkTerm withForeignF scope fx).isNone = true := by decide
example : (checkTerm withF scope (.call "F" .nil)).isNone = true := by decide
example : (checkTerm withF scope (.call "OR" .nil)).isNone = true := by decide
example : allowedCall "IF" = false := by decide
example : allowedCall "EQUAL" = false := by decide
example : allowedCall "NOT" = false := by decide
example : allowedCall "λ" = false := by decide
example : (checkTerm empty scope (.var "W")).isNone = true := by decide
example : (checkTerm empty ⟨["NIL"], by decide⟩ (.var "NIL")).isNone = true := by decide
example : (checkTerm empty scope (.quote consQuote)).isSome = true := by decide
example : (checkTerm empty scope (.quote (.symbol "ACL2::T"))).isNone = true := by decide
example : (checkTerm empty scope (.quote (.cons Object.nil (.nat 1)))).isNone = true := by decide

-- The kernel allows a natural in a substitution. The bridge rejects the resulting quotation.
private def natInstance := Formula.pequal (.quote (.nat 1)) (.quote (.nat 1))

example : (Appeal.node .instantiation natInstance [axiomRefl]
    (some [("X", .quote (.nat 1))])).check prefixContext = true := by decide

example : (checkFormula empty scope natInstance).isNone = true := by decide

#guard match (Wire.readObject "((lambda (x) x) y)" >>= Wire.decodeTerm) with
  | .error _ => true
  | _ => false

-- Exact stock objects for the syntactic quotation fragment.
private def stockModel := ACL2.Standard.objectModel empty (fun _ _ => ACL2.Standard.Object.nil)

example : ((Quotation.cons .truth .nil).translate : ACL2.Term empty 0).eval stockModel Fin.elim0 =
    ACL2.Standard.Object.cons ACL2.Standard.Object.truth ACL2.Standard.Object.nil :=
  Quotation.eval_translate _ _

example : axiomRefl.check prefixContext = true := by decide

private def W := ACL2.World.bare empty
private def targetRefl : ScopedFormula empty scope.names.length :=
  let x : ScopedTerm empty scope.names.length := .var ⟨0, by decide⟩
  .equal x x

private theorem ordinaryRefl : W.Provable targetRefl.sentence :=
  checked_reflexivity (source := .var "X") (scope := scope) (by rfl)

example (source : Formula) (target : ScopedFormula empty scope.names.length)
    (accepted : (Appeal.node .theorem source [] none).check ⟨[], [], [source]⟩ = true)
    (translated : checkFormula empty scope source = some target) :
    W.presentation.Derives {target.sentence} target.sentence := by
  refine accepted_leaf_derives (Or.inr rfl) accepted translated ?_
  intro f hf q hq
  have same : f = source := by simpa using hf
  subst f
  have sameTarget : q = target := Option.some.inj (hq.symm.trans translated)
  subst q
  exact Set.mem_singleton _

private def thmName : ACL2.Name := ⟨"MILAWA", "REFLEXIVITY"⟩
private theorem fresh : W.Fresh thmName := ⟨rfl, rfl⟩

example : ACL2.Book W (W.addTheorem thmName fresh targetRefl.sentence ordinaryRefl) :=
  .cons (.defthm fresh _ ordinaryRefl) (.nil _)

-- Reindexing along a fresh definition uses the existing checked presentation arrow.
example (p : ScopedFormula W.signature 3) :
    let σ := W.presentation.defineHom (name := callName "F") rfl (.var (0 : Fin 1))
    (p.map σ.signature).sentence = p.sentence.map σ.signature :=
  ScopedFormula.sentence_map _ p

private structure Replayed where
  next : Context
  target : ScopedFormula empty scope.names.length
  valid : ∀ interpret, next.Valid interpret
  holds : ∀ interpret, target.sentence.Holds (objectModel empty interpret)

private def replayEvent (event : VerifyEvent) {ctx : Context}
    (valid : ∀ interpret, ctx.Valid interpret) : Except String Replayed :=
  match h : event.apply ctx, ht : checkFormula empty scope event.statement with
  | some next, some target =>
    .ok {
      next, target
      valid := fun interpret => (VerifyEvent.apply_sound (valid interpret) h).2
      holds := fun interpret => (check_valid (objectCorrespondence empty interpret)
        (fun x => ⟨x, rfl⟩) ht).mpr (VerifyEvent.apply_sound (valid interpret) h).1
    }
  | none, _ => .error s!"rejected Milawa event {event.name}"
  | _, none => .error s!"rejected ACL2 fragment for {event.name}"

private def replayOriginal (text : String) : Except String (List String) := do
  let [first, second] ← Wire.readPrefix 2 text | throw "expected two original VERIFY events"
  if first.name != "THEOREM-SUBSTITUTE-INTO-NOT-PEQUAL" || second.name != "THEOREM-NOT-T-OR-NOT-NIL" then
    throw "unexpected original VERIFY event names"
  let checked ← replayEvent first prefixContext_valid
  let _ ← replayEvent second checked.valid
  return [first.name, second.name]

public def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "usage: ACL2Bridge.lean <sha256-verified 100.events>")
  for name in (← IO.ofExcept (replayOriginal (← IO.FS.readFile path))) do
    IO.println s!"Milawa accepted and ACL2 translation checked: {name}"
  return 0

#print axioms ScopedFormula.eval_boolean
#print axioms check_map
#print axioms check_eval
#print axioms check_valid
#print axioms accepted_eval
#print axioms accepted_holds
#print axioms accepted_of_premises
#print axioms accepted_leaf_derives
#print axioms checked_reflexivity
#print axioms comorphism
#print axioms entails_iff
#print axioms entails_of_pi_derives
#print axioms semanticPiMap
