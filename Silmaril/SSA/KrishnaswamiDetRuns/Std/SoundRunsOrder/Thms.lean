module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Std.SoundOrder.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Std.SoundRunsOrder

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrder.lean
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {R : Bool → CRuleD16 → Prop}
  (hLaw : ∀ b, R b .law → EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b)
  (hDet : ∀ b, R b .det → EqSemRuns.DetSoundOrder (poolEqRuns 𝔸))
  (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
  (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)

include hLaw hDet hU hRoT

/-- At the standard heap, only the four indicated families of enabled-rule obligations remain. -/
theorem CDerOn.soundOrder_std {j : CJudg (thr 𝔸) (eff 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R j) :
    Ref.CJudg.SemOrder (fun _ => poolEqRuns 𝔸) j :=
  CDerOn.proof_soundOrder_std hLaw hDet hU hRoT h

theorem CEq.sound_std_order {b : Bool} {j : CEqJ (thr 𝔸)}
    (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg b)) :
    j.HoldsRuns (poolEqRuns 𝔸) :=
  CEq.proof_sound_std_order hLaw hDet hU hRoT h

theorem CDerOn.reg_order_std {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (eff 𝔸).E Γ} (h : _root_.SSA.RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ CEffRegR L r P ((eff 𝔸).fx ε) :=
  CDerOn.soundOrder_std hLaw hDet hU hRoT h

end

end SSA.V4b3f8f5b.SC.Std

namespace SSA.V4b3f8f5b.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem satOrder_std (hF : Ref.PoolForkLawsRuns (thr 𝔸) (eff 𝔸))
    (hRo : Ref.PoolRoLawsOrder (thr 𝔸) (eff 𝔸))
    (hAx : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}, ax 𝔸 L s s' P →
      (scRuns (thr 𝔸)).ValidReg L s P → (scRuns (thr 𝔸)).ValidReg L s' P → PoolEqAtRuns s s' P)
    (hOD : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k} {A : sigD16.Ty}
      (P : Assn (model 𝔸).toInterpretation (A :: Γ)) {R : CAssn (thr 𝔸) Γ}
      (r : CTm (thr 𝔸) Γ ξ k .reg),
      (scRuns (thr 𝔸)).ValidReg L (.observe A P r.wkG) R → (scRuns (thr 𝔸)).ValidReg L r R →
      PoolEqAtRuns (.observe A P r.wkG) r R) (b : Bool) :
    EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b :=
  Ref.satOrder_ofPool SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 hF hRo
    (poolInnerLawsRuns SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked hAx hOD) b

theorem satOrder_std_ofTrees (hF : Ref.PoolForkLawsRuns (thr 𝔸) (eff 𝔸))
    (hRo : PoolRoLawsTrees (thr 𝔸)) (hEnd : Ref.RoEndsTot (thr 𝔸) (eff 𝔸))
    (hAx : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}, ax 𝔸 L s s' P →
      (scRuns (thr 𝔸)).ValidReg L s P → (scRuns (thr 𝔸)).ValidReg L s' P → PoolEqAtRuns s s' P)
    (hOD : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k} {A : sigD16.Ty}
      (P : Assn (model 𝔸).toInterpretation (A :: Γ)) {R : CAssn (thr 𝔸) Γ}
      (r : CTm (thr 𝔸) Γ ξ k .reg),
      (scRuns (thr 𝔸)).ValidReg L (.observe A P r.wkG) R → (scRuns (thr 𝔸)).ValidReg L r R →
      PoolEqAtRuns (.observe A P r.wkG) r R) (b : Bool) :
    EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b :=
  satOrder_std hF (Ref.poolRoLawsOrder hEnd hRo) hAx hOD b

end SSA.V4b3f8f5b.SC.Std
