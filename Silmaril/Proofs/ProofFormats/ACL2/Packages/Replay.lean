module

public import Silmaril.ProofFormats.ACL2.Packages.Replay.Defs
public import Silmaril.ProofFormats.ACL2.Packages.Recursive.Thms
public import Silmaril.Logic.ACL2.Recursive.Institution.Thms

public section

namespace Silmaril.Proofs.ProofFormats.ACL2.PackageReplay

open Silmaril.Logic.ACL2 Silmaril.ProofFormats.ACL2.PackageReplay

variable {W : World} {producer : Producer W} {M : Model W.signature}

theorem consumerEquation_mem (replay : Replay producer) :
    definitionEquation (producer.world.signature.addSymbol replay.consumer.name replay.consumer.arity)
      ((Term.app producer.symbol replay.actuals).map
        (Signature.addInclusion replay.consumer.fresh.1 replay.consumer.arity)) ∈
      replay.world.presentation.equations := by
  rw [← replay.body_eq]
  exact ⟨_, _, _, producer.world.presentation.define_body_new replay.consumer.fresh.1 _, rfl⟩

theorem expand (replay : Replay producer) (size : Recursive.CdrSize M.primitives)
    (hM : W.Models M) : ∃ N : Model replay.world.signature, replay.world.Models N ∧
      N.reduct replay.book.extension.presentation.signature =
        (producer.admission.terminates (M := M) size).model := by
  let admitted := producer.admission.terminates (M := M) size
  have models : producer.world.Models admitted.model :=
    producer.admission.lowered.block.modelBy_models (fresh := producer.namesFresh)
      admitted.wellFounded admitted.decreases hM
  exact replay.book.expand admitted.model models

end Silmaril.Proofs.ProofFormats.ACL2.PackageReplay
