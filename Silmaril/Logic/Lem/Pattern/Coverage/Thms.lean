module

public import Silmaril.Logic.Lem.Pattern.Coverage.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Coverage

/-! # Sound coverage certificates for ordered pattern matches -/

public section

namespace Silmaril.Logic.Lem.Pattern

open Core

theorem Cube.covers_sound (bits : Bits) {fuel : Nat} {cs : List Cube}
    (h : Cube.covers fuel cs = true) : ∃ c ∈ cs, c.accepts bits :=
  Proofs.cube_covers_sound bits h

variable [TypeModel] [Observations] {F : Fragment} {M : Model F} {n : Nat}
  {l : Locals n} {a r : Ty n}

theorem Pat.cube_sound (p : Pat M a) {c : Cube} (h : p.cube = some c) (δ : TyEnv n)
    (x : Val δ a) (ρ : Env δ l.ctx) (ha : c.accepts (observe δ a x)) :
    ∃ σ, p.Matches δ x l ρ σ :=
  Proofs.cube_sound p h δ x ρ ha

theorem covers_of_hasCatchAll {cs : List (Clause M l a r)} (h : hasCatchAll cs = true) : Covers cs :=
  Proofs.covers_of_hasCatchAll h

theorem covered_sound {cs : List (Clause M l a r)} (h : covered cs = true) : Covers cs :=
  Proofs.covered_sound h

end Silmaril.Logic.Lem.Pattern
