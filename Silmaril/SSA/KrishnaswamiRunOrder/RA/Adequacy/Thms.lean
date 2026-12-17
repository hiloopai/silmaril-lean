module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.RA.Adequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-! ## (RA-T1′) -/

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}
    {ε : 𝓔.E []}

/-- (RA-T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOn.run_triple_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  CValidReg.run_triple_ra R (CDerOn.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hR hR' h).1 hPre

omit [Nonempty T.Fml] in
/-- A closed program with a derivable judgement, without `eq-effect`, keeps the frame as a
memory on the RA pool. -/
theorem CDerOn.exits_frame_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m m' : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) {B : Finset 𝔸} {x : I.ty A}
    (hex : RAV.RPoolExits R.MR
      (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m B x m') :
    ∃ p', Join p' g m' :=
  CValidReg.exits_frame_ra R (CDerOn.valid_std (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔
      hR hR' h).1 hPre hp hcur hj hex

/-- (RA-T1′) for a derivable judgement, in the total mode, without `eq-effect`. -/
theorem CDerOn.run_tripleTotal_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra R (CDerOn.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hR hR' h).1 hPre

end Closed

/-! ## (RA-E) -/

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hSg hAx

/-- **(RA-E), with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes on the RA machine. -/
theorem CDerOn.ctxEq_inner_ra (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg false L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (CDerOn.ctxEq_inner (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hAx h𝓔 h)

omit [Nonempty T.Fml] hSg in
/-- The equality of pools of a model with an RA machine over its machine of threads, in the order of
four clauses, satisfies every law, those of threads and locks too (`Ref.poolThreadLaws`), if the two
sides of each axiom are equal at the type when they are valid.  On runs: `sat_eqPoolR_ra`. -/
theorem sat_eqPool_ra : (eqPool (T := T) R).SatRun (effStd R) 𝓔 Ax true :=
  proof_sat_eqPool_ra R hAx

/-- **(RA-E), with the laws of threads.**  An equation of regions derived with the laws of threads
and locks is an equality by programs with holes on the RA machine.  If `Rl true` has the rule
`det`, or `fix-unif`, the equality of pools is to have what the rule asks; nothing is asked for
the laws. -/
theorem CDerOn.ctxEq_thr_ra (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (hDet : Rl true .det → (eqPool (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (eqPool (T := T) R).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (CDerOn.ctxEq_thr _ _ _ _ hSg hAx h𝓔
    (fun _ => sat_eqPool_ra R @hAx) hDet hU h)

/-- **(RA-E), with the laws of threads, from the equality on runs.**  An equation of regions
derived with the rules `Rl` at the flag `true` is an equality by programs with holes on the RA
machine, if the equality of pools on runs satisfies the laws, where `Rl true` has the rule `law`,
and has what the rules `det` and `fix-unif` ask, where `Rl true` has them.  As
`CDerOn.ctxEq_thr_ra`, with `det` and `fix-unif` asked of the equality on runs. -/
theorem CDerOn.ctxEq_thr_raR_of_sat (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (hLaw : Rl true .law → (eqPoolR (T := T) R).SatRun (effStd R) 𝓔 Ax true)
    (hDet : Rl true .det → (eqPoolR (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (eqPoolR (T := T) R).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (CDerOn.ctxEq_thrR _ _ _ _ hSg h𝓔 hAx hLaw hDet hU h)

omit [Nonempty T.Fml] hSg in
/-- **The equality of pools on runs of a model with an RA machine over its machine of threads
satisfies every law**, those of threads and locks too (`Designated.Ref.poolThreadLawsR`), if no action of the
machine of threads is blocked and the two sides of each axiom are equal at the type when they are
valid. -/
theorem sat_eqPoolR_ra (hnb : ∀ a w, I.mach.step a w ≠ some ∅) :
    (eqPoolR (T := T) R).SatRun (effStd R) 𝓔 Ax true :=
  proof_sat_eqPoolR_ra R hAx hnb

/-- **(RA-E), with the laws of threads, on runs.**  An equation of regions derived with the laws of
threads and locks is an equality by programs with holes on the RA machine, where no action of the
machine of threads is blocked.  If `Rl true` has the rule `det`, or `fix-unif`, the equality of
pools on runs is to have what the rule asks; nothing is asked for the laws. -/
theorem CDerOn.ctxEq_thr_raR (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (h𝓔 : 𝓔.ActValid)
    {Rl : Bool → CRuleD16 → Prop}
    (hDet : Rl true .det → (eqPoolR (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (eqPoolR (T := T) R).Unif)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_thr_raR_of_sat R hSg @hAx h𝓔 (fun _ => sat_eqPoolR_ra R @hAx hnb) hDet hU h

end Eq

end Ref

/-! ## The standard model -/

namespace RAV

open _root_.SSA.RAV _root_.SSA.Designated.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open _root_.SSA.RunOrder.Ref

section Std

variable {𝓔 : CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)}
  {Rl : Bool → CRuleD16 → Prop}

/-- **(RA-T1′) at the standard model, partial mode**: a closed program typed from the
specifications of the standard actions, on the RA machine `overT 𝔸`. -/
theorem run_triple_std (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  CDerOn.run_triple_ra (overT 𝔸) Designated.SC.Std.specs_valid h𝓔 hR hR' h hPre

/-- **(RA-T1′) at the standard model, total mode.** -/
theorem run_tripleTotal_std (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (Designated.SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  CDerOn.run_tripleTotal_ra (overT 𝔸) Designated.SC.Std.specs_valid h𝓔 hR hR' h hPre

/-- **(RA-E) at the standard model**: an equation of regions derived with no law of threads from
the specifications of the standard actions is an equality by programs with holes on the RA
machine `overT 𝔸`, if the two sides of each axiom are equal at the type when they are valid. -/
theorem ctxEq_inner_std (h𝓔 : 𝓔.ActValid)
    (hAx : ∀ {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy}
      {L : LTyR (Designated.SC.Std.thr 𝔸).parts Γ l} {s s' : CTm (Designated.SC.Std.thr 𝔸) Γ ξ l .reg}
      {P : CAssn (Designated.SC.Std.thr 𝔸) Γ},
      Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyR (Designated.SC.Std.thr 𝔸).parts Γ l}
    {r r' : CTm (Designated.SC.Std.thr 𝔸) Γ ξ l .reg} {P : CAssn (Designated.SC.Std.thr 𝔸) Γ}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.eqReg false L r r' P)) :
    (overT 𝔸).CtxEq (Designated.SC.Std.thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_inner_ra (overT 𝔸) Designated.SC.Std.specs_valid hAx h𝓔 h

/-- **(RA-E) at the standard model, with the laws of threads and locks**: an equation of regions
derived from the specifications, the effects and the heap equations of the standard model, with
the laws of threads and locks, is an equality by programs with holes on the RA machine `overT 𝔸`.
If `Rl true` has the rule `det`, or `fix-unif`, the equality of pools is to have what the rule
asks. -/
theorem ctxEq_thr_std
    (hDet : Rl true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (Designated.SC.Std.effSem 𝔸))
    (hU : Rl true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyR (Designated.SC.Std.thr 𝔸).parts Γ l}
    {r r' : CTm (Designated.SC.Std.thr 𝔸) Γ ξ l .reg} {P : CAssn (Designated.SC.Std.thr 𝔸) Γ}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (Designated.SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl (.eqReg true L r r' P)) :
    (overT 𝔸).CtxEq (Designated.SC.Std.thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Over.ctxEq_iff.2 (RunOrder.SC.Std.CEq.ctxEq_std hDet hU h)

end Std

end RAV

end SSA.RunOrder
