module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Defs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

/-- The unit is fixed by every permutation. -/
theorem NomSepAlg.smul_emp {𝔸 : Type*} {W : Type*} [NomSepAlg 𝔸 W] (π : FinPerm 𝔸) :
    π • (SepAlg.emp : W) = SepAlg.emp :=
  NomSepAlg.proof_smul_emp π

theorem avoids_iff {𝔸 : Type*} {X : Type*} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X]
    (B : Finset 𝔸) (x : X) : Avoids B x ↔ Disjoint B (supp x) :=
  ⟨fun ⟨_, hs, hd⟩ => hd.mono_right (supp_subset hs), fun h => ⟨_, supp_supports x, h⟩⟩

end SSA
