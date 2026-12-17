module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaBetaLab.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaFix

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaFix.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}
  {l : S.LTy} {L : LTyR T.parts Γ l}

section Parts

variable (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .roInv)

include hlaw hR

theorem CDer.fixNat_of {b : Bool} {k k' k'' : S.LTy} {K' : LTyR T.parts Γ k''}
    {K : LTyR T.parts Γ k'} {M : LTyR T.parts Γ k} {s : CTm T Γ ξ l (.lab k'')}
    {u : CTm T Γ ξ k'' (.lab k')} {t : CTm T Γ ξ (.prod k' k) (.lab k)}
    (hs : CDer 𝒪 𝓔 Ax (.lab .part L s K')) (hu : CDerOn 𝒪 𝓔 Ax R (.lab .part K' u K))
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod K M) t M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (.fix (u.ssubst s) t)
      (.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))) M) :=
  CDer.proof_fixNat_of hlaw hR hs hu ht

theorem CDer.fixDiag_of {b : Bool} {k k' : S.LTy} {K : LTyR T.parts Γ k'}
    {M : LTyR T.parts Γ k} {s : CTm T Γ ξ l (.lab k')}
    {t : CTm T Γ ξ (.prod (.prod k' k) k) (.lab k)}
    (hs : CDer 𝒪 𝓔 Ax (.lab .part L s K))
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod (.prod K M) M) t M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (.fix s (.fix .stoup t))
      (.fix s (t.ssubst (.pair .stoup (.snd .stoup)))) M) :=
  CDer.proof_fixDiag_of hlaw hR hs ht

end Parts

theorem CDer.fix_pair_meet {A : S.Ty} {P₁ P₂ : CAssn T (A :: Γ)} {φ₁ φ₂ : Fx}
    {s : CTm T Γ ξ l (.lab (.arr A))} (h₁ : CDer 𝒪 𝓔 Ax (.lab .part L s (.arr A P₁ φ₁)))
    (h₂ : CDer 𝒪 𝓔 Ax (.lab .part L s (.arr A P₂ φ₂))) :
    CDer 𝒪 𝓔 Ax (.lab .part L
      (.fix s (.fst (.pair (.pair (.fst .stoup) (.fst .stoup)) (.snd .stoup))))
      (.prod (.arr A P₁ φ₁) (.arr A P₂ φ₂))) :=
  CDer.proof_fix_pair_meet h₁ h₂

end Ref

end SSA.Va743ddf4
