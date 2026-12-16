module

public import Silmaril.SSA.Krishnaswami.Ref.Equal.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Run.Holds.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Equal.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

universe u

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S}

variable {l k k' : S.LTy}

theorem AgreeLab.subRev {t t' : RTm I Γ l (.lab k)} {M M' : LTyR I Γ k} (h : AgreeLab t t' M)
    (hM : M.SubRev M') : AgreeLab t t' M' := fun γ e => (h γ e).mono (hM.1 γ e)

end Ref

end SSA
