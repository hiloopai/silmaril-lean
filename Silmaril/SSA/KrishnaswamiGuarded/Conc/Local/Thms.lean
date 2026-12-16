module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.Local.Defs
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Conc.Local

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Local.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

namespace CTm

/-- **The tree of a local term has only actions of the model**, which do not consult the
frame. -/
theorem den_local (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → (t : CTm T Γ ξ l P) → t.Local →
    (γ : I.env Γ) → CSemLocal T l P (t.den γ) :=
  @proof_den_local 𝔸 _ _ S W _ I T hL hW1

/-- The tree of a local region has only actions of the model, which do not consult the frame. -/
theorem den_local_reg (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} (r : CTm T Γ ξ l .reg) (h : r.Local) (γ : I.env Γ) :
    Machine.Acts (I.Mt.LocalNode T.Fml) (r.den γ) :=
  den_local hL hW1 r h γ

end CTm

end Ref

end SSA.Guarded
