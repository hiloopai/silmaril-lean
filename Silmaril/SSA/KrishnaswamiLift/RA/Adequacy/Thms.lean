module

public import Silmaril.SSA.KrishnaswamiStep2.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea

open Designated Designated.SC
open Designated.Ref hiding CEffAlg CJudg
open _root_.SSA.Ref (CRuleD16)
open Vff77e904.Ref (CEffAlg CJudg)
open V60339516.Ref (CDerOn)
open Designated.RAV _root_.SSA.RAV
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

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}
    {ε : 𝓔.E []}

/-- A closed partial typing gives a framed RA scheduler triple with views. -/
theorem CDerOn.run_triple_ra_seg
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vff77e904.Ref.CDerOn.run_triple_ra_seg R hSg h𝓔 hA1 hR hR' h.toPrevious hPre

omit [Nonempty T.Fml] in
/-- Every RA exit retains the original frame as a summand of its final memory. -/
theorem CDerOn.exits_frame_ra_seg
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m m' : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) {B : Finset 𝔸} {x : I.ty A}
    (hex : RAV.RPoolExits R.MR
      (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m B x m') :
    ∃ p', Join p' g m' :=
  Vff77e904.Ref.CDerOn.exits_frame_ra_seg R hSg h𝓔 hA1 hR hR' h.toPrevious hPre hp hcur hj hex

/-- A closed total typing with the observation in the postcondition also excludes divergence and deadlock. -/
theorem CDerOn.run_tripleTotal_ra_seg
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  Vff77e904.Ref.CDerOn.run_tripleTotal_ra_seg R hSg h𝓔 hA1 hR hR' h.toPrevious hPre

end Closed

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hSg hAx

/-- An inner region equation gives RA contextual equality. -/
theorem CDerOn.ctxEq_inner_ra (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg false L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.Ref.CDerOn.ctxEq_inner_ra R hSg hAx h𝓔 hA1 h.toPrevious

/-- Use the four-clause pool equality to interpret a region equation with thread laws. -/
theorem CDerOn.ctxEq_thr_raS (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hDet : Rl true .det → (Designated.Ref.eqPool (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (Designated.Ref.eqPool (T := T) R).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.Ref.CDerOn.ctxEq_thr_raS R hSg hAx h𝓔 hA1 hDet hU h.toPrevious

/-- Use the pool equality on runs, with law satisfaction supplied explicitly. -/
theorem CDerOn.ctxEq_thr_ra_of_sat (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hLaw : Rl true .law → Vff77e904.SC.EqSem.Sat (Designated.Ref.eqPoolR (T := T) R) (effStd R) 𝓔 Ax true)
    (hDet : Rl true .det → (Designated.Ref.eqPoolR (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (Designated.Ref.eqPoolR (T := T) R).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.Ref.CDerOn.ctxEq_thr_ra_of_sat R hSg hAx h𝓔 hA1 hLaw hDet hU h.toPrevious

/-- Nonblocking model actions discharge the law premise for the pool equality on runs. -/
theorem CDerOn.ctxEq_thr_ra (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (h𝓔 : 𝓔.ActValid)
    {Rl : Bool → CRuleD16 → Prop} (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hDet : Rl true .det → (Designated.Ref.eqPoolR (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (Designated.Ref.eqPoolR (T := T) R).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.Ref.CDerOn.ctxEq_thr_ra R hSg hAx hnb h𝓔 hA1 hDet hU h.toPrevious

end Eq

end Ref

namespace RAV

open Designated.SC.Std (thr specs model)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Std

variable {𝓔 : CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)}
  {Rl : Bool → CRuleD16 → Prop}

/-- The standard closed partial typing gives an RA scheduler triple. -/
theorem run_triple_std_seg (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vff77e904.RAV.run_triple_std_seg h𝓔 hA1 hR hR' h.toPrevious hPre

/-- The standard closed total typing gives a total RA scheduler triple. -/
theorem run_tripleTotal_std_seg (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  Vff77e904.RAV.run_tripleTotal_std_seg h𝓔 hA1 hR hR' h.toPrevious hPre

/-- Interpret an inner region equation at the standard RA machine. -/
theorem ctxEq_inner_std (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hAx : ∀ {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy}
      {L : LTyR (thr 𝔸).parts Γ l} {s s' : CTm (thr 𝔸) Γ ξ l .reg}
      {P : CAssn (thr 𝔸) Γ},
      Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {r r' : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.eqReg false L r r' P)) :
    (overT 𝔸).CtxEq (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.RAV.ctxEq_inner_std h𝓔 hA1 hAx h.toPrevious

/-- Interpret a standard equation with thread laws, excluding the whole-lock acquire rule. -/
theorem ctxEq_thr_std (hA1 : ∀ b, ¬ Rl b .acquire1)
    (hDet : Rl true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (Designated.SC.Std.effSem 𝔸))
    (hU : Rl true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {r r' : CTm (thr 𝔸) Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl (.eqReg true L r r' P)) :
    (overT 𝔸).CtxEq (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.RAV.ctxEq_thr_std hA1 hDet hU h.toPrevious

end Std

end RAV

end SSA.V2cf150ea
