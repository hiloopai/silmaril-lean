module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.ChildStops.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.ChildStops

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ChildStops.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace CTm

/-- **In the tree of a term, no child of a `fork` returns.** -/
theorem den_stops : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → (t : CTm T Γ ξ l P) →
    (γ : I.env Γ) → CSemStops T l P (t.den γ) :=
  @proof_den_stops 𝔸 _ _ S W _ I T

/-- In the tree of a region, no child of a `fork` returns. -/
theorem den_childStops {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg) (γ : I.env Γ) :
    Tree.ChildStops (r.den γ) :=
  den_stops r γ

end CTm

end Ref

end SSA.Interpreted
