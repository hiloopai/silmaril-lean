module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Restrict.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Atomic.Restrict

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Restrict.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom

universe u

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S S' : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] [NomSepAlg 𝔸 W]

/-- The restriction of an equivariant machine is equivariant. -/
theorem restrict_equivariant {M : Machine 𝔸 S' W} (hM : M.Equivariant) (f : ActSig.Hom 𝔸 S S') :
    (M.restrict f).Equivariant :=
  proof_restrict_equivariant hM f

/-- The restriction of a machine that invents no name invents no name. -/
theorem restrict_noInvent {M : Machine 𝔸 S' W} (hM : M.NoInvent) (f : ActSig.Hom 𝔸 S S') :
    (M.restrict f).NoInvent :=
  proof_restrict_noInvent hM f

/-- If no action of the machine blocks, none of the restriction does. -/
theorem restrict_not_blocked {M : Machine 𝔸 S' W} (hM : ∀ a w, M.step a w ≠ some ∅)
    (f : ActSig.Hom 𝔸 S S') (a : S.Act) (w : W) : (M.restrict f).step a w ≠ some ∅ :=
  proof_restrict_not_blocked hM f a w

end Machine

end SSA
