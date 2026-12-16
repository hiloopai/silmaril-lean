module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ChildStops.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.ChildStops

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ChildStops.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

namespace CTm

/-- **In the tree of a term, no child of a `fork` returns.** -/
theorem den_stops : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → (t : CTm T Γ ξ l P) →
    (γ : I.env Γ) → CSemStops T l P (t.den γ) :=
  @proof_den_stops 𝔸 _ _ S 𝒟 𝒩 W _ I T

/-- In the tree of a region, no child of a `fork` returns. -/
theorem den_childStops {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    Tree.ChildStops (r.den γ) :=
  den_stops r γ

end CTm

end Ref

end SSA.Designated
