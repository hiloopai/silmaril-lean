module

public import Silmaril.SSA.Krishnaswami.Ghost.Step.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ghost.Machine

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Machine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The machine with ghost steps is equivariant and invents no name

* `withGhost_equivariant`: the extended machine is equivariant if the given one is.
* `withGhost_noInvent`: (I8) for the extended machine.  Uses (W1), for `exhale`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

theorem withGhost_equivariant (h₀ : M₀.Equivariant) : (M₀.withGhost El).Equivariant :=
  proof_withGhost_equivariant h₀

theorem withGhost_noInvent (h₀ : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    (M₀.withGhost El).NoInvent :=
  proof_withGhost_noInvent h₀ hW1

end Machine

end SSA
