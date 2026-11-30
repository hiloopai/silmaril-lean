module

public import Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.DataElab.WriteThroughCache.Enqueue

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache

open Resolution Data.Tagged

universe u

variable (policy : Tagged.Policy.{u}) (invalid : Tagged.CollectionPolicy.{u})
variable (seq : SequencePolicy.{u}) (external : ExternalInterpretation Value.{u} interfaceSignature)
variable (ρ s t : BindingId → Value.{u}) (w : Nat → Value.{u})

/-- A standard numeric call evaluates its arguments and uses the pinned primitive. -/
theorem eval_numeric (unit : Nat) (op : Tagged.NumericPrimitive) (found) (args : List SourceTerm) :
    eval policy invalid seq external ρ s t w (numeric unit op found args) =
      (policy.primitive op).apply (args.map (eval policy invalid seq external ρ s t w)) :=
  EnqueueProofs.eval_numeric policy invalid seq external ρ s t w unit op found args

/-- The expanded Sequences Len agrees with tagged length on a tuple-valued memQ. -/
theorem length_agrees (slot : Nat) (entries : List Value.{u}) (queue : s memQ = .tuple entries) :
    eval policy invalid seq external ρ s t w (lengthTerm slot (.flexible memQ)) = (s memQ).len seq :=
  EnqueueProofs.length_agrees policy invalid seq external ρ s t w slot entries queue

/-- The expanded Sequences Append enqueues the exact current processor and
buffered request, preserving the order and multiplicity of the current queue. -/
theorem append_agrees (slot : Nat) (entries : List Value.{u}) (queue : s memQ = .tuple entries) :
    eval policy invalid seq external ρ s t w (appendTerm slot) =
      (s memQ).append seq (.tuple [w 0, (s buf).apply policy.numeric (w 0)]) :=
  EnqueueProofs.append_agrees policy invalid seq external ρ s t w slot entries queue

/-- The original RdMiss branch enqueues, changes ctl[p] to waiting, and
preserves the source UNCHANGED frame. -/
theorem rdMiss_denotation (p : Value.{u}) (entries : List Value.{u}) (limit : Int)
    (queue : s memQ = .tuple entries) (capacity : ρ qLen = .integer limit) :
    (eval policy invalid seq external ρ s t (withWitness w 0 p) rdMissTerm).isTrue ↔
      rdMissStep policy seq ρ s t p entries limit :=
  EnqueueProofs.rdMiss_denotation policy invalid seq external ρ s t w p entries limit queue capacity

/-- The original DoWr branch enqueues the current request and updates the
cache, buffer, and controller. The Proc bound uses the tagged function policy. -/
theorem doWr_denotation (p : Value.{u}) (entries : List Value.{u}) (limit : Int)
    (queue : s memQ = .tuple entries) (capacity : ρ qLen = .integer limit) :
    (eval policy invalid seq external ρ s t (withWitness w 0 p) doWrTerm).isTrue ↔
      doWrStep policy invalid seq ρ s t p entries limit :=
  EnqueueProofs.doWr_denotation policy invalid seq external ρ s t w p entries limit queue capacity

end Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache
