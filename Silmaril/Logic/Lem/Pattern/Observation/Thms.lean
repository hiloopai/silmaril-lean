module

public import Silmaril.Logic.Lem.Pattern.Observation.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Natural

public section

namespace Silmaril.Logic.Lem.Pattern

theorem Cube.successors_sound (k x : Nat) (h : (successors k).accepts (.nat x)) :
    ∃ y, x = y + k ∧ ∀ p, Bits.nat y p = Bits.nat x (List.replicate k false ++ p) :=
  Proofs.successors k x h

theorem Cube.numeral_sound (k x : Nat) (h : (numeral k).accepts (.nat x)) : x = k :=
  Proofs.numeral k x h

end Silmaril.Logic.Lem.Pattern
