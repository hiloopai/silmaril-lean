module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Std.EffOrder.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEffectGen.Std.SoundOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundOrder.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Effect soundness of region and label derivations in the standard SC model. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.reg_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
    (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸)) (hRo : ∀ b, ¬ R b .roInv)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg μ L r P ε)) :
    CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.proof_eg_reg_effR_std hDS hDF hRo hR hR' h

theorem CDerOn.lab_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
    (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸)) (hRo : ∀ b, ¬ R b .roInv)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {μ : Mode} {k' : SSA.Std.sigD16.LTy}
    {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.lab μ L t M)) : CEffLabR L t M :=
  CDerOn.proof_eg_lab_effR_std hDS hDF hRo hR hR' h

end

end SC.Std

end SSA.Designated

namespace SSA.SC.Std.CDerOn
export _root_.SSA.Designated.SC.Std.CDerOn (reg_effR_std lab_effR_std)
end SSA.SC.Std.CDerOn
