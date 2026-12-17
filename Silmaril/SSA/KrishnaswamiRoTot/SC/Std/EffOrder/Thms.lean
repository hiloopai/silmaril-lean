module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.EffOrder.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EffStd.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Std.EffOrder

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/EffOrder.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem CDerOn.effR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab)
    {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) :
    V4b3f8f5b.SC.CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.proof_effR_std hA1 hR hR' h

theorem CDerOn.effLabR_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {k' : sigD16.LTy}
    {t : CTm (thr 𝔸) Γ ξ k (.lab k')} {M : LTyR (thr 𝔸).parts Γ k'}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.lab .part L t M)) : V4b3f8f5b.SC.CEffLabR L t M :=
  Vff77e904.Ref.CJudg.effLabR_of_valid not_blocked
    (V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h)

theorem effR_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε')) :
    V4b3f8f5b.SC.CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ ((eff 𝔸).fx ε') :=
  proof_effR_forkJoin_of_der hA1 hR hR' P Q c r h h'

end

end SSA.V029ee33c.SC.Std
