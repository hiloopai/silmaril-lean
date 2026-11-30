module

public import Silmaril.ProofFormats.ACL2.AppendToNil.Defs
public import Silmaril.Logic.ACL2.Structural.Thms
import Silmaril.Proofs.ProofFormats.ACL2.AppendToNil

@[expose] public section

namespace Silmaril.ProofFormats.ACL2.AppendToNil

open Silmaril.Logic.ACL2 Silmaril.Logic.ACL2.Recursive

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem admittedModels {P : Primitives} (size : CdrSize P) :
    world.Models (admittedModel size) :=
  Proofs.ProofFormats.ACL2.AppendToNil.admittedModels size

/-- The native statement, reconstructed from the two checked source equations by CDR induction. -/
theorem rightIdentity : Structural.World.Provable world exportedTarget :=
  Proofs.ProofFormats.ACL2.AppendToNil.rightIdentity

theorem inputChecked : Structural.World.Checked world :=
  Proofs.ProofFormats.ACL2.AppendToNil.inputChecked

theorem nameFresh : world.Fresh theoremName := ⟨rfl, rfl⟩

def output : World :=
  Structural.World.addTheorem world theoremName nameFresh exportedTarget rightIdentity

def book : Structural.Book world output :=
  .defthm nameFresh exportedTarget rightIdentity (.nil _)

/-- The checked theorem event gives a structural π consequence with empty extra premises. -/
theorem piConsequence : (Structural.pi.I.obj output.presentation).Derives ∅ exportedTarget :=
  (book.checked inputChecked).pi_derives (.global (p := exportedTarget) (Or.inr ⟨theoremName, rfl⟩))

theorem standardHolds : exportedTarget.Holds (admittedModel Standard.objectCdrSize) :=
  Structural.Derives.sound rightIdentity _ Structural.objectLaws (admittedModels _)

end Silmaril.ProofFormats.ACL2.AppendToNil
