module

public import Silmaril.SSA.Krishnaswami.Ref.Sound.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ref.Sound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Sound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- Theory 6.2 (a) and (d). -/
theorem Der.sound {Sg : Specs I} {𝓔 : EffAlg I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r r' : RTm I Γ l .reg) (P : Assn I Γ),
      Sg.ax L r r' P → EqReg L r r' P)
    {j : Judg I 𝓔} (h : Der Sg 𝓔 j) : j.Valid :=
  Der.proof_sound hE hI hW1 hW2 hSg hAx h

end Ref

end SSA
