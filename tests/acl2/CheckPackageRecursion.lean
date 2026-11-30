module

import Silmaril.ProofFormats.ACL2.Packages.Recursive.Thms
import all Silmaril.ProofFormats.ACL2.Packages.Recursive.Defs
import all Silmaril.ProofFormats.ACL2.Packages.Defs
import all Silmaril.Logic.ACL2.Packages.Defs
import Silmaril.Logic.ACL2.Standard.Objects.CdrSize
meta import Silmaril.ProofFormats.ACL2.Packages.Recursive.Defs
meta import Silmaril.ProofFormats.ACL2.Packages.Defs

namespace Silmaril.ProofFormats.ACL2.PackageRecursive.Tests

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Standard Silmaril.Logic.ACL2.Recursive

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def setup : String := include_str "package-recursive/setup.lsp"
def source : String := include_str "package-recursive/copy-spine.lisp"

def sourceReader : PackageReader :=
  (PackageReader.start.readSetup setup).toOption.get (by decide +kernel)

def copySpine : Name := ⟨"SILMARIL-RECURSIVE", "copySpine"⟩
def foreignSpine : Name := ⟨"SILMARIL-RECURSIVE-OTHER", "copySpine"⟩

def certificate : Certificate := .ite (.ite (.apply [.base, .cdr 1]) (.cdr 1)) .base

def admitted : Admitted World.initial :=
  (admit sourceReader.env World.initial source 0 certificate).toOption.get (by decide +kernel)

def lowered := admitted.lowered
def block := lowered.block
def self : block.members.Symbol 2 := lowered.self

example : self.val = copySpine := by decide +kernel

example : lowered.source.formals =
    [⟨"SILMARIL-RECURSIVE", "XS"⟩, ⟨"SILMARIL-RECURSIVE", "KEEP"⟩] := by decide +kernel

example : block.signature.arity foreignSpine = none := by decide +kernel

example : block.signature.arity copySpine = some 2 := by decide +kernel

def oldModel : Model World.initial.signature := ⟨objectPrimitives, fun f => nomatch f.property⟩

theorem termination : OrdinalAdmission.Terminates block oldModel (admitted.ordinalMeasure objectCdrSize) :=
  admitted.terminates (M := oldModel) objectCdrSize

/-- Independently elaborate the same resolved Lisp body as an ordinary term, with the
canonical self name and arity supplied by the recursive block's signature. -/
def sourceBody : Term block.signature 2 :=
  (elaborateResolvedTerm block.signature lowered.source.formals lowered.source.body).toOption.get
    (by decide +kernel)

theorem bodyAgreement : sourceBody = (block.body self).toTerm block := by
  refine congrArg (fun args : Fin 2 → Term block.signature 2 =>
    Term.ite (.consp (.var 0))
      (.ite (.var 1) (.cons (.car (.var 0)) (.app (block.symbol self) args))
        (.app (block.symbol self) args)) .nil) ?_
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have same : j = 0 := Fin.eq_zero j
    subst j
    rfl

/-- The admitted value-model interpretation satisfies the equation of the read
source, including calls written with either spelling of the self name. -/
theorem sourceEquation (env : Fin 2 → Object) :
    termination.model.interpret (block.symbol self) env = sourceBody.eval termination.model env := by
  rw [bodyAgreement]
  exact (Sentence.holds_eq termination.model _ _).mp (termination.equation_holds self) env

def errorOf {α ε : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

def check (text : String) (slot : Nat := 0) (cert : Certificate := certificate) :
    Option AdmissionError := errorOf (admit sourceReader.env World.initial text slot cert)

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def reject (label : String) (got : Option AdmissionError) (expected : AdmissionError) :
    IO Unit :=
  require s!"{label}: unexpected {repr got}" (decide (got = some expected))

def checkMutations : IO Unit := do
  reject "self-call package"
    (check (source.replace "silmaril-recursive::|copySpine|" "silmaril-recursive-other::|copySpine|"))
    (.source (.unknownFunction foreignSpine))
  reject "self-call arity"
    (check (source.replace "(|copySpine| (cdr xs) keep)" "(|copySpine| (cdr xs))"))
    (.source (.wrongArity copySpine 2 1))
  reject "formal home"
    (check (source.replace "silmaril-recursive::xs" "silmaril-recursive-other::xs"))
    (.source (.unboundVariable ⟨"SILMARIL-RECURSIVE-OTHER", "XS"⟩))
  let wrongImport := setup.replace " cons car cdr nil" " cons car silmaril-recursive-other::cdr nil"
  let result : Except AdmissionError (Admitted World.initial) := do
    let reader ← (PackageReader.start.readSetup wrongImport).mapError .source
    admit reader.env World.initial source 0 certificate
  reject "CDR import home" (errorOf result)
    (.source (.unknownFunction ⟨"SILMARIL-RECURSIVE-OTHER", "CDR"⟩))
  -- The unchanged actual remains a well-typed recursive call.
  let unchangedArgument := source.replace "(cdr xs)" "xs"
  require "nondecreasing call did not lower" (lower sourceReader.env World.initial unchangedArgument).isOk
  reject "nondecreasing actual" (check unchangedArgument) .certificate
  reject "wrong measured formal" (check source 1) .certificate
  reject "out-of-range measured formal" (check source 2) (.measureSlot 2 2)
  reject "wrong CDR guard" (check source 0 (.ite (.ite (.apply [.base, .cdr 0]) (.cdr 1)) .base))
    .certificate
  IO.println "Checked the packaged recursive equation and rejected eight concrete mutations."

#print axioms admitted
#print axioms Admitted.accepted
#print axioms Admitted.terminates
#print axioms bodyAgreement
#print axioms sourceEquation

end Silmaril.ProofFormats.ACL2.PackageRecursive.Tests

public def main : IO Unit :=
  Silmaril.ProofFormats.ACL2.PackageRecursive.Tests.checkMutations
