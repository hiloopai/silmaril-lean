module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Std.EffOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundOrder.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.proof_eg_reg_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
    (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸)) (hRo : ∀ b, ¬ R b .roInv)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg μ L r P ε)) :
    CEffRegR L r P ((eff 𝔸).fx ε) :=
  _root_.SSA.RunOrder.Ref.CDerOn.reg_effR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hDS hDF hRo hR hR' h

theorem CDerOn.proof_eg_lab_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
    (hDS : DetSeq (thr 𝔸)) (hDF : DetLoop (thr 𝔸)) (hRo : ∀ b, ¬ R b .roInv)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {μ : Mode} {k' : SSA.Std.sigD16.LTy}
    {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.lab μ L t M)) : CEffLabR L t M :=
  _root_.SSA.RunOrder.Ref.CDerOn.lab_effR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hDS hDF hRo hR hR' h

end

end SC.Std

end SSA.Designated
