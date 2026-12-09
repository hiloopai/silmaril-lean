module

public import Silmaril.ProofFormats.ACL2.Packages.Replay.Defs
public import Silmaril.ProofFormats.ACL2.Packages.Recursive.Thms
public import Silmaril.Logic.ACL2.Recursive.Institution.Thms
import Silmaril.Proofs.ProofFormats.ACL2.Packages.Replay

public section

namespace Silmaril.ProofFormats.ACL2.PackageReplay

open Silmaril.Logic.ACL2

variable {W : World} {producer : Producer W} {M : Model W.signature}

/-- The consumer equation stored in the final world calls the included producer. -/
theorem Replay.consumerEquation_mem (replay : Replay producer) :
    definitionEquation (producer.world.signature.addSymbol replay.consumer.name replay.consumer.arity)
      ((Term.app producer.symbol replay.actuals).map
        (Signature.addInclusion replay.consumer.fresh.1 replay.consumer.arity)) ∈
      replay.world.presentation.equations :=
  Proofs.ProofFormats.ACL2.PackageReplay.consumerEquation_mem replay

/-- The final model realizes both books and reduces to the producer's checked
well-founded model along the consumer book extension. -/
theorem Replay.expand (replay : Replay producer) (size : Recursive.CdrSize M.primitives)
    (hM : W.Models M) : ∃ N : Model replay.world.signature, replay.world.Models N ∧
      N.reduct replay.book.extension.presentation.signature =
        (producer.admission.terminates (M := M) size).model :=
  Proofs.ProofFormats.ACL2.PackageReplay.expand replay size hM

end Silmaril.ProofFormats.ACL2.PackageReplay
