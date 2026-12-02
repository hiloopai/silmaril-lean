module

import Silmaril.ProofFormats.ACL2.Packages.Replay.Thms
import all Silmaril.ProofFormats.ACL2.Packages.Replay.Defs
import all Silmaril.ProofFormats.ACL2.Packages.Recursive.Defs
import all Silmaril.ProofFormats.ACL2.Packages.Defs
import all Silmaril.Logic.ACL2.Packages.Defs
import Silmaril.Logic.ACL2.Standard.Objects.CdrSize
meta import Silmaril.ProofFormats.ACL2.Packages.Replay.Thms
meta import Silmaril.Logic.ACL2.Standard.Objects.CdrSize

namespace Silmaril.ProofFormats.ACL2.PackageReplay.Tests

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Standard

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def setup : String := include_str "../../../../../tests/acl2/package-replay/setup.lsp"
def recursiveSource : String := include_str "../../../../../tests/acl2/package-recursive/copy-spine.lisp"
def consumerSource : String := include_str "../../../../../tests/acl2/package-replay/use-spine.lisp"
def reader : PackageReader := (PackageReader.start.readSetup setup).toOption.get (by decide +kernel)
def certificate : Recursive.Certificate := .ite (.ite (.apply [.base, .cdr 1]) (.cdr 1)) .base

def producer : Producer World.initial :=
  (admitProducer reader.env World.initial "copy-spine" recursiveSource 0 certificate).toOption.get
    (by decide +kernel)

def replay : Replay producer :=
  (includeConsumer producer consumerSource).toOption.get (by decide +kernel)

def home : Name := ⟨"SILMARIL-RECURSIVE", "copySpine"⟩
def foreignHome : Name := ⟨"SILMARIL-RECURSIVE-OTHER", "copySpine"⟩
def wrapper : Name := ⟨"SILMARIL-REPLAY", "REPLAY-SPINE"⟩

example : producer.symbol.val = home := by decide +kernel
example : replay.consumer.name = wrapper := by decide +kernel
example : producer.world.signature.arity wrapper = none := by decide +kernel
example : replay.world.signature.arity home = some 2 := by decide +kernel
example : replay.world.signature.arity wrapper = some 2 := by decide +kernel

def oldModel : Model World.initial.signature := ⟨objectPrimitives, fun f => nomatch f.property⟩

theorem oldModels : World.initial.Models oldModel :=
  World.valid_bare _ _ (fun _ ⟨_, _, _, body, _⟩ => nomatch body)

def wrapperSymbol : replay.world.signature.Symbol 2 :=
  producer.world.signature.addSymbol replay.consumer.name replay.consumer.arity

def importedSymbol : replay.world.signature.Symbol 2 :=
  (Signature.addInclusion replay.consumer.fresh.1 replay.consumer.arity).symbol producer.symbol

theorem wrapperEquation_mem :
    definitionEquation wrapperSymbol (.app importedSymbol .var) ∈
      replay.world.presentation.equations := by
  have args : replay.actuals = (Term.var : Fin 2 → Term producer.world.signature 2) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have same : j = 0 := Fin.eq_zero j
      subst j
      rfl
  have equation := replay.consumerEquation_mem
  rw [args] at equation
  exact equation

/-- Both admitted bodies live in one model, and the consumer forwards all
valuations to the imported producer. -/
theorem replayModel : ∃ M : Model replay.world.signature, replay.world.Models M ∧
    ∀ env, M.interpret wrapperSymbol env = M.interpret importedSymbol env := by
  obtain ⟨M, models, _⟩ := replay.expand (M := oldModel) objectCdrSize oldModels
  exact ⟨M, models, (Sentence.holds_eq M _ _).mp (models _ (Or.inl wrapperEquation_mem))⟩

def producerModel : Model producer.world.signature :=
  (producer.admission.terminates (M := oldModel) objectCdrSize).model

private def require (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def reject {α : Type} (label : String) (result : Except ReplayError α)
    (expected : ReplayError) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly admitted")
  | .error err => require s!"{label}: unexpected {repr err}" (decide (err = expected))

def checkReplay : IO Unit := do
  let input := Object.cons (.integer 4) (.cons (.integer 7) (.integer 9))
  let output := Object.cons (.integer 4) (.cons (.integer 7) .nil)
  let eval (keep : Object) : Object := replay.consumer.body.eval producerModel (Fin.cases input (fun _ => keep))
  require "native true sample" (decide (eval Object.truth = output))
  require "native NIL sample" (decide (eval Object.nil = Object.nil))
  reject "missing include" (includeConsumer producer (consumerSource.replace "(include-book \"copy-spine\")" ""))
    (.consumer .unsupportedInclude)
  reject "wrong include" (includeConsumer producer (consumerSource.replace "\"copy-spine\"" "\"other\""))
    (.includeMismatch "copy-spine" "other")
  reject "include options" (includeConsumer producer
    (consumerSource.replace "\"copy-spine\"" "\"copy-spine\" :dir :system"))
    (.consumer .unsupportedInclude)
  reject "wrong include head home" (includeConsumer producer
    (consumerSource.replace "(include-book" "(silmaril-recursive-other::include-book"))
    (.consumer .unsupportedInclude)
  reject "wrong arity" (includeConsumer producer (consumerSource.replace "items silmaril-replay::keep" "items"))
    (.consumer (.wrongArity home 2 1))
  let wrongHome := consumerSource.replace "(|copySpine|" "(silmaril-recursive-other::|copySpine|"
  reject "unknown home" (includeConsumer producer wrongHome) (.consumer (.unknownFunction foreignHome))
  let oldWorld := World.bare (Signature.empty.add foreignHome 2)
  match admitProducer reader.env oldWorld "copy-spine" recursiveSource 0 certificate with
  | .error err => throw (IO.userError s!"fixture with old function: {repr err}")
  | .ok producerWithOld =>
    reject "declared but wrong home" (includeConsumer producerWithOld wrongHome) (.wrongCallee home foreignHome)
  reject "bad termination certificate"
    (admitProducer reader.env World.initial "copy-spine" recursiveSource 0 .base)
    (.producer .certificate)
  IO.println "Checked the two-book model, matched two native samples, and rejected eight mutations."

#print axioms producer
#print axioms replay
#print axioms Replay.consumerEquation_mem
#print axioms Replay.expand
#print axioms replayModel

#eval checkReplay

end Silmaril.ProofFormats.ACL2.PackageReplay.Tests
