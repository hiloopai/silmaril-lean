module

public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Adequacy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.RA.Adequacy

/-!
# Closed and contextual RA consequences on segments

[**Neel Krishnaswami**](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`lean/SSA/RA/Adequacy.lean` at `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
See the [RA guide](../../../../../docs/ssa/ssa-v2/krishnaswami-ro-tot-ra.md) for the rule sets and names.
-/

public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC
open Designated.SC.Std (ax effSem model specs specs_valid thr)
open _root_.SSA.V029ee33c.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRule → Prop}
    {ε : 𝓔.E []}

/-- Partial correctness of a closed region, including its idle RA frame. -/
theorem CDerOn.run_triple_ra_seg
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  CValidReg.run_triple_ra R (CDerOn.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hA1 hR hR' h).1 hPre

omit [Nonempty T.Fml] in
/-- Every exit preserves the idle frame. This result needs no inhabitant of the formula type. -/
theorem CDerOn.exits_frame_ra_seg
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m m' : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) {B : Finset 𝔸} {x : I.ty A}
    (hex : RAV.RPoolExits R.MR
      (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m B x m') :
    ∃ p', Join p' g m' :=
  CDerOn.proof_exits_frame_ra_seg R hSg h𝓔 hA1 hR hR' h hPre hp hcur hj hex

/-- Total scheduler triple from a closed total typing returning the observation. -/
theorem CDerOn.run_tripleTotal_ra_seg
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra R (CDerOn.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hA1 hR hR' h).1 hPre

end Closed

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hSg hAx

/-- Contextual equality from an inner equation. -/
theorem CDerOn.ctxEq_inner_ra (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRule → Prop}
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg false L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (CDerOn.ctxEq_inner (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hAx h𝓔 (hEE := hEE) hA1 h)

/-- Transfer the SC thread equation for the four-clause pool equality. -/
theorem CDerOn.ctxEq_thr_raS (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRule → Prop}
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (hDet : Rl true .det → (Designated.Ref.eqPool (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (Designated.Ref.eqPool (T := T) R).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (CDerOn.ctxEq_thrS _ _ _ _ hSg hAx h𝓔 (hEE := hEE) hA1
    (fun _ => Vff77e904.Ref.sat_eqPoolS_ra R @hAx) hDet hU h)

/-- Use the supplied pool laws, determinism and uniformity for thread equality. -/
theorem CDerOn.ctxEq_thr_ra_of_sat (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRule → Prop}
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (hLaw : Rl true .law → Vff77e904.SC.EqSem.Sat (Designated.Ref.eqPoolR (T := T) R) (effStd R) 𝓔 Ax true)
    (hDet : Rl true .det → (Designated.Ref.eqPoolR (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (Designated.Ref.eqPoolR (T := T) R).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (CDerOn.ctxEq_thr_seg _ _ _ _ hSg h𝓔 hAx (hEE := hEE) hA1 hLaw hDet hU h)

/-- Use the generated pool laws for the thread equation. -/
theorem CDerOn.ctxEq_thr_ra (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (h𝓔 : 𝓔.ActValid)
    {Rl : Bool → CRule → Prop} (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (hDet : Rl true .det → (Designated.Ref.eqPoolR (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (Designated.Ref.eqPoolR (T := T) R).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_thr_ra_of_sat R hSg @hAx h𝓔 (hEE := hEE) hA1 (fun _ => Vff77e904.Ref.sat_eqPool_ra R @hAx hnb) hDet hU h

end Eq

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Std

variable {𝓔 : Ref.CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)}
  {Rl : Bool → CRule → Prop}

/-- Closed partial segment triple at the standard model. -/
theorem run_triple_std_seg (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  CDerOn.run_triple_ra_seg (overT 𝔸) specs_valid h𝓔 hA1 hR hR' h hPre

/-- Closed total segment triple at the standard model. -/
theorem run_tripleTotal_std_seg (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ∀ b, ¬ Rl b .eqEffectReg) (hR' : ∀ b, ¬ Rl b .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  CDerOn.run_tripleTotal_ra_seg (overT 𝔸) specs_valid h𝓔 hA1 hR hR' h hPre

/-- The inner equation at the standard model. -/
theorem ctxEq_inner_std (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (hAx : ∀ {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy}
      {L : LTyR (thr 𝔸).parts Γ l} {s s' : CTm (thr 𝔸) Γ ξ l .reg}
      {P : CAssn (thr 𝔸) Γ},
      Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {r r' : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.eqReg false L r r' P)) :
    (overT 𝔸).CtxEq (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_inner_ra (overT 𝔸) specs_valid hAx h𝓔 (hEE := hEE) hA1 h

/-- The thread equation at the standard model. -/
theorem ctxEq_thr_std (hA1 : ∀ b, ¬ Rl b .acquire1)
    (hEE : ¬ Rl true .eqEffectReg ∧ ¬ Rl true .eqEffectLab)
    (hDet : Rl true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : Rl true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {r r' : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) Rl (.eqReg true L r r' P)) :
    (overT 𝔸).CtxEq (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Over.ctxEq_iff.2 (SC.Std.CEq.ctxEq_std_seg (hEE := hEE) hA1 hDet hU h)

end Std

end RAV

end SSA.V029ee33c
