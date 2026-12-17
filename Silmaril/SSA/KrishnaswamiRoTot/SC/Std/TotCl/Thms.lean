module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.TotClSound.Thms
public import Silmaril.SSA.KrishnaswamiStartedSC.Std.TotCl.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Std.TotCl

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/TotCl.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std
open V029ee33c.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section SoundTotCl

variable {R : Bool → CRule → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

include hU

/-- Joint standard soundness. Full uniformity is required wherever fixUnif is enabled. -/
theorem CDerOn.sound_std {j : CJudg (thr 𝔸) (Vff77e904.SC.Std.eff 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R j) : V933cfb5a.Ref.CJudg.Sem (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.proof_sound_std hU h

/-- A total standard typing yields hereditary safety and the run effect of the region. -/
theorem CDerOn.regT_std {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (V5f8fd950.Ref.scTotCl (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((Vff77e904.SC.Std.eff 𝔸).fx ε) :=
  CDerOn.sound_std hU h

theorem CEq.sound_std {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg b j)) : j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.proof_sound_std hU h

theorem CDerOn.reg_std {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((Vff77e904.SC.Std.eff 𝔸).fx ε) :=
  CDerOn.sound_std hU h

end SoundTotCl

section Sound

variable {R : Bool → CRule → Prop}
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)

include hU

theorem CDerOn.totCl_std {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {r : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .tot L r P ε)) :
    (V5f8fd950.Ref.scTotCl (thr 𝔸)).ValidReg L r P :=
  (CDerOn.sound_std hU h).1

theorem CDerOn.totCl_std_lab {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ l} {t : CTm (thr 𝔸) Γ ξ l (.lab k)}
    {M : LTyR (thr 𝔸).parts Γ k}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.lab .tot L t M)) :
    (V5f8fd950.Ref.scTotCl (thr 𝔸)).ValidLab L t M :=
  (CDerOn.sound_std hU h).1

end Sound

end SSA.V029ee33c.SC.Std
