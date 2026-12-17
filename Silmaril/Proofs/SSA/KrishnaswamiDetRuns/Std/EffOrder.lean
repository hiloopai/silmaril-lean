module

public import Silmaril.SSA.KrishnaswamiRunOrder.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EffOrder.lean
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

theorem CDerOn.proof_effR_std {Ax : CAx (thr 𝔸)} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) :
    CEffRegR L r P ((eff 𝔸).fx ε) :=
  Ref.CJudg.effR_of_valid not_blocked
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
  Ref.effR_forkJoin SSA.Std.equivariantD16 Heap.w1 P Q c r
    (_root_.SSA.RunOrder.Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h).1
    (_root_.SSA.RunOrder.Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h').1
    (CDerOn.proof_effR_std hR hR' h')

end

end SSA.V4b3f8f5b.SC.Std
