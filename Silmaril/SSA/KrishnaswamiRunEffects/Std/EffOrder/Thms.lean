module

public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrderRules.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Std.EffOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EffOrder.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Designated.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.effR_std {Ax : CAx (thr 𝔸)} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) :
    CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.proof_effR_std hR hR' h

theorem CDerOn.effLabR_std {Ax : CAx (thr 𝔸)} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {k' : SSA.Std.sigD16.LTy}
    {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.lab .part L t M)) : CEffLabR L t M :=
  CJudg.effLabR_of_valid not_blocked
    (_root_.SSA.RunOrder.Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h)

theorem effR_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε')) :
    CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ ((eff 𝔸).fx ε') :=
  proof_effR_forkJoin_of_der hR hR' P Q c r h h'

end

end SC.Std

end SSA.Designated

-- Original SC spellings resolve to the same constants.

namespace SSA.SC.Std.CDerOn
export _root_.SSA.Designated.SC.Std.CDerOn (effLabR_std effR_std)
end SSA.SC.Std.CDerOn

namespace SSA.SC.Std
export _root_.SSA.Designated.SC.Std (effR_forkJoin_of_der)
end SSA.SC.Std
