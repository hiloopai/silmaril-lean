module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.MetaLawLeft

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaLawLeft.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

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

/-- The effect of the rest of a region is below the effect of the region. -/
theorem CEffAlg.le_seq_right (P : CAssn T Γ) (g ε : 𝓔.E Γ) : 𝓔.le P ε (𝓔.seq g ε) :=
  CEffAlg.proof_le_seq_right P g ε

section Laws

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}
  {t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}

theorem GenReg.observe_discard_aux (hS : ∀ c, c.isGen = true → R false c)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    (h : GenReg 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) μ L t P ε) :
    ∀ {A : S.Ty} (Q : Assn I (A :: Γ)) (r : CTm T Γ ξ l .reg) (P' : CAssn T Γ),
      t = .observe A Q r.wkG → P'.Entails P → CDerOn 𝒪 𝓔 Ax R (.reg μ L r P' ε) :=
  GenReg.proof_observe_discard_aux hS hE hE' h

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), `observe-discard`**: `Γ | k : L ⊢ observe x. Q; r : P ! ε`, for `r` without `x`, gives
`Γ | k : L ⊢ r : P ! ε`. -/
theorem CDerOn.observe_discard {A : S.Ty} {Q : Assn I (A :: Γ)} {r : CTm T Γ ξ l .reg}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (.observe A Q r.wkG) P ε)) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε) :=
  GenReg.observe_discard_aux hS hE hE' (h.gen_reg hS hI hE hE') Q r P rfl fun _ _ hw => hw

end Laws

end Ref

end SSA.Vff77e904
