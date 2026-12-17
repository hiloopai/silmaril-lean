module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EffOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundOrder.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDerOn)
open SSA.Vff77e904.SC.Std (eff_actValid)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

/-- Run effects for a region in either mode without ro-inv or eq-effect. -/
theorem CDerOn.reg_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg μ L r P ε)) :
    V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  V60339516.Ref.CDerOn.reg_effR equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hRo hR hR' h

/-- Run effects for a label in either mode without ro-inv or eq-effect. -/
theorem CDerOn.lab_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {μ : Mode} {k' : sigD16.LTy}
    {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.lab μ L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  V60339516.Ref.CDerOn.lab_effR equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hRo hR hR' h

end SSA.V2cf150ea.SC.Std
