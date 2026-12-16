module

public import Silmaril.SSA.AssertionPowerset.GhostExamples.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.GhostExamples.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Ghost

open SSA.SepAlg

theorem reset_valid (f : Bool → Bool) : Triple bits (reset f) (fun _ => {Heap.cell 0 false}) :=
  Proofs.reset_valid f

theorem inhale_loses_identity :
    Equal {emp} (seq (inhale bits) (fun _ => reset id)) (seq (inhale bits) (fun _ => reset Bool.not))
        (fun _ => {Heap.cell 0 false}) ∧
      ∀ h ∈ bits, reset id h ≠ reset Bool.not h :=
  Proofs.inhale_loses_identity

theorem assume_write_dependent :
    ¬ Commutes (star {emp} bits) (assumePart {Heap.cell 0 true}) (Heap.write 0 true) :=
  Proofs.assume_write_dependent

end Silmaril.SSA.AssertionPowerset.Ghost
