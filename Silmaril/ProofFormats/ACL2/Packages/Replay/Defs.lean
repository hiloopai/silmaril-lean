module

public import Silmaril.ProofFormats.ACL2.Packages.Recursive.Defs
public import Silmaril.Logic.ACL2.Recursive.Institution.Defs

public section

namespace Silmaril.ProofFormats.ACL2.PackageReplay

open Silmaril.Logic.ACL2

inductive ReplayError where
  | invalidBookName (name : String)
  | producer (error : PackageRecursive.AdmissionError)
  | consumer (error : PackageSourceError)
  | includeMismatch (expected actual : String)
  | wrongCallee (expected actual : Name)
  | expectedCall
  deriving DecidableEq, Repr

/-- A caller-supplied sibling book name bound to the checked admission of its source.
Both books use the same package setup. -/
structure Producer (W : World) where
  private mk ::
  env : PackageEnv
  path : String
  admission : PackageRecursive.Admitted W

/-- Only literal sibling basenames, without `.lisp`, are supported. -/
def admitProducer (env : PackageEnv) (W : World) (path source : String)
    (measureSlot : Nat) (certificate : Recursive.Certificate) : Except ReplayError (Producer W) := do
  let chars := path.toList
  if chars.isEmpty || !chars.all (fun c => c.isAlpha || c.isDigit || c == '-') then
    throw (.invalidBookName path)
  let admission ← (PackageRecursive.admit env W source measureSlot certificate).mapError .producer
  return Producer.mk env path admission

theorem Producer.namesFresh {W : World} (producer : Producer W) :
    producer.admission.lowered.block.TheoremNamesFresh W :=
  fun {name n} h =>
    have same : name = producer.admission.lowered.source.name :=
      PackageRecursive.memberName (n := n) ⟨name, h⟩
    same.symm ▸ producer.admission.lowered.fresh.2

@[expose] def Producer.world {W : World} (producer : Producer W) : World :=
  producer.admission.lowered.block.extendWorld W producer.namesFresh

def Producer.extension {W : World} (producer : Producer W) : W.Extension producer.world :=
  producer.admission.lowered.block.worldExtension W producer.namesFresh

@[expose] def Producer.symbol {W : World} (producer : Producer W) :
    producer.world.signature.Symbol producer.admission.lowered.source.formals.length :=
  producer.admission.lowered.block.symbol producer.admission.lowered.self

/-- A checked consumer body directly calls the admitted producer at its declared arity.
Its arguments are ordinary terms in the producer's world. -/
structure Replay {W : World} (producer : Producer W) where
  private mk ::
  consumer : PackageDefinition producer.world
  actuals : Fin producer.admission.lowered.source.formals.length →
    Term producer.world.signature consumer.arity
  body_eq : consumer.body = .app producer.symbol actuals

/-- Check the include path and admit a fresh wrapper relative to the included producer.
The typed call must refer to the included producer's home symbol. -/
def includeConsumer {W : World} (producer : Producer W) (source : String) :
    Except ReplayError (Replay producer) := do
  let (path, defn) ← (readPackageDependentDefinition producer.env source).mapError .consumer
  if path != producer.path then throw (.includeMismatch producer.path path)
  let consumer ← (admitResolvedDefinition producer.world defn).mapError .consumer
  match h : consumer.body with
  | .app (n := n) f actuals =>
    if same : f.val = producer.symbol.val then
      have arity : producer.admission.lowered.source.formals.length = n :=
        Option.some.inj (producer.symbol.property.symm.trans (same ▸ f.property))
      let args := fun i => actuals (i.cast arity)
      return Replay.mk consumer args (by
        subst n
        have hf : f = producer.symbol := Subtype.ext same
        simpa only [args, hf, Fin.cast_eq_self] using h)
    throw (.wrongCallee producer.symbol.val f.val)
  | _ => throw .expectedCall

@[expose] def Replay.world {W : World} {producer : Producer W} (replay : Replay producer) : World :=
  replay.consumer.world

def Replay.book {W : World} {producer : Producer W} (replay : Replay producer) :
    Book producer.world replay.world :=
  .cons replay.consumer.event (.nil _)

def Replay.extension {W : World} {producer : Producer W} (replay : Replay producer) :
    W.Extension replay.world :=
  producer.extension.comp replay.book.extension

end Silmaril.ProofFormats.ACL2.PackageReplay
