module

public import Silmaril.SSA.Krishnaswami.Std.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaRewrite.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {Sg : Ref.Specs (model 𝔸)}
  {Ax : Ref.CAx (thr 𝔸)} {l : sig.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

theorem proof_eff_threadCongrRev : (effRev 𝔸).ThreadCongr where
  joinT _ _ _ _ := .inr (Fx.le_refl _)
  detach _ _ _ _ := .inr (Fx.le_refl _)
  acquire _ _ _ _ := .inr (Fx.le_refl _)
  acquire1 _ _ _ _ := .inr (Fx.le_refl _)
  release _ _ _ _ := .inr (Fx.le_refl _)
  destroy _ _ _ _ := .inr (Fx.le_refl _)

end Std

end SSA
