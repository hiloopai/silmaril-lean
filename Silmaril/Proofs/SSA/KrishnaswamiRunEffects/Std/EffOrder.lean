module

public import Silmaril.SSA.KrishnaswamiRunEffects.Conc.EffOrderRules.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EffOrder.lean
   Revision 8534662a670c931932688fa01a0e2080c3c3ea1b. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Designated.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.proof_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) :
    CEffRegR L r P ((eff 𝔸).fx ε) :=
  CJudg.effR_of_valid not_blocked
    (_root_.SSA.RunOrder.Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h)

theorem proof_effR_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε')) :
    CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ ((eff 𝔸).fx ε') :=
  effR_forkJoin SSA.Std.equivariantD16 Heap.w1 P Q c r
    (_root_.SSA.RunOrder.Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h).1
    (_root_.SSA.RunOrder.Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h').1
    (CDerOn.proof_effR_std hR hR' h')

end

end SC.Std

end SSA.Designated
