module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Std.EffOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundOrder.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.proof_reg_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg μ L r P ε)) :
    CEffRegR L r P ((eff 𝔸).fx ε) :=
  Ref.CDerOn.reg_effR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hRo hR hR' h

theorem CDerOn.proof_lab_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → _root_.SSA.Ref.CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {μ : Mode} {k' : SSA.Std.sigD16.LTy}
    {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.lab μ L t M)) : CEffLabR L t M :=
  Ref.CDerOn.lab_effR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hRo hR hR' h

end

end SSA.V4b3f8f5b.SC.Std
