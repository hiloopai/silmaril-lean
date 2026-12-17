module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.SoundOrder.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EffOrder.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/SoundOrder.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.reg_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {μ : Mode}
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg μ L r P ε)) :
    V4b3f8f5b.SC.CEffRegR L r P ((Vff77e904.SC.Std.eff 𝔸).fx ε) :=
  Ref.CDerOn.reg_effR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hRo hR hR' h

theorem CDerOn.lab_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hRo : ∀ b, ¬ R b .roInv)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {μ : Mode} {k' : SSA.Std.sigD16.LTy}
    {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.lab μ L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  Ref.CDerOn.lab_effR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    not_blocked hRo hR hR' h

end

end SC.Std

end SSA.Va743ddf4
