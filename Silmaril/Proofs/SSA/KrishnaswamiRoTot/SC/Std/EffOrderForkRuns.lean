module

public import Silmaril.SSA.KrishnaswamiPartialRo.Std.EffOrderForkRuns.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.SoundRunsOrderLaws.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/EffOrderForkRuns.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k}

theorem proof_effR_forkJoin_of_der_runs {R : Bool → CRule → Prop}
    (hDet : ∀ b, R b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
    (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif) (hRT : ¬ R false .roInvTot)
    {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R
      (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L (.slet (.lam r.wk) c) P₀ ε')) :
    V4b3f8f5b.SC.CEffRegR L (.fork P Q c (.join (.var .z) r.wk)) P₀ ((eff 𝔸).fx ε') :=
  V4b3f8f5b.Ref.effR_forkJoin_runs equivariantD16 Heap.w1 P Q c r
    (CDerOn.reg_std_ofDet hDet hU hRT h).1
    (CDerOn.reg_std_ofDet hDet hU hRT h').1
    (CDerOn.reg_std_ofDet hDet hU hRT h').2

end

end SSA.V029ee33c.SC.Std
