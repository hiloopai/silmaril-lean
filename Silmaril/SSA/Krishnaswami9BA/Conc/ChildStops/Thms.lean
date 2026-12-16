module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.ChildStops.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Term.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.ChildStops

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ChildStops.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTm9BA

/-- **In the tree of a term, no child of a `fork` returns.** -/
theorem den_stops : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → (t : CTm9BA T Γ ξ l P) →
    (γ : I.env Γ) → CSemStopsD16 T l P (t.den γ) :=
  @proof_den_stops 𝔸 _ _ S W _ I T

/-- In the tree of a region, no child of a `fork` returns. -/
theorem den_childStops {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) :
    Tree.ChildStops (r.den γ) :=
  den_stops r γ

end CTm9BA

end Ref

end SSA
