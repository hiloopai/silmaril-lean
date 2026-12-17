module

public import Silmaril.SSA.RAInterference.Defs
import Silmaril.Proofs.SSA.RAInterference.Necessity

/-! New results on Krishnaswami's *ssa-v2* §9.5 comparison with DKL. -/

@[expose] public section

namespace SSA.RAInterference

open RADKL RARelease.Sequence

variable {n : ℕ} {V X : Type} {t : Trace n V} {x : X} {p q : Prog n V X}

/-- All concrete rewrites, even those internal to a primitive or bind,
admit an ordered placement of the program's actions. -/
theorem placed_of_concrete (tr : p.concrete t x) :
    t.Valid ∧ Placed t.last x p t.first t.steps := Proofs.necessary tr

end SSA.RAInterference
