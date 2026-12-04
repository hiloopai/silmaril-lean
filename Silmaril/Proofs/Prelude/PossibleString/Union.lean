module

import Silmaril.Prelude.PossibleString.Union.Thms

namespace Silmaril.Proofs.Prelude.PossibleString.Union

universe u

open Silmaril.PossibleString

theorem defined_iff {α : Type u} (p q : DPoint α) :
    (partialUnion p q).isSome ↔ compatible p.point q.point :=
  partialUnion_defined_iff p q

theorem commutative {α : Type u} (p q : DPoint α) :
    partialUnion p q = partialUnion q p :=
  partialUnion_comm p q

end Silmaril.Proofs.Prelude.PossibleString.Union
