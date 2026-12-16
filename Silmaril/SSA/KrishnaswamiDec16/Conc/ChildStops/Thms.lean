module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.ChildStops.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.ChildStops

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ChildStops.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTmD16

/-- **In the tree of a term, no child of a `fork` returns.** -/
theorem den_stops : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTmD16 T Γ l P) →
    (γ : I.env Γ) → CSemStopsD16 T l P (t.den γ) :=
  @proof_den_stops 𝔸 _ _ S W _ I T

/-- In the tree of a region, no child of a `fork` returns. -/
theorem den_childStops {Γ : Ctx S} {l : S.LTy} (r : CTmD16 T Γ l .reg) (γ : I.env Γ) :
    Tree.ChildStops (r.den γ) :=
  den_stops r γ

end CTmD16

end Ref

end SSA
