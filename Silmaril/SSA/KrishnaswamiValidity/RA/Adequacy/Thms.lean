module

public import Silmaril.SSA.Krishnaswami9BA.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiValidity.RA.Typed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqPoolThr.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.RA.Adequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-! ## (RA-T1′) -/

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
  {r : CTm9BA T [] .nil (.arr A) .reg} {Pre : Set W}

variable {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} {Rl : Bool → CRuleD16 → Prop} {ε : 𝓔.E []}

/-- (RA-T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem Graded.CDerOn.run_triple_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : Graded.CDerOn Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostD16 Q (Obs.obs ⊤ ∅)) ∅)) :=
  CValidReg9BA.run_triple_ra R (Graded.CDerOn.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hR hR' h).1 hPre

omit [Nonempty T.Fml] in
/-- A closed program with a derivable judgement, without `eq-effect`, keeps the frame as a
memory on the RA pool. -/
theorem Graded.CDerOn.exits_frame_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : Graded.CDerOn Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m m' : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) {B : Finset 𝔸} {x : I.ty A}
    (hex : RAV.RPoolExits R.MR
      (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m B x m') :
    ∃ p', Join p' g m' :=
  CValidReg9BA.exits_frame_ra R (Graded.CDerOn.valid_std (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hR hR' h).1 hPre hp hcur hj hex

/-- (RA-T1′) for a derivable judgement, in the total mode, without `eq-effect`. -/
theorem Graded.CDerOn.run_tripleTotal_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : Graded.CDerOn Sg 𝓔 Ax Rl (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostTD16 Q) ∅)) :=
  CValidRegT9BA.run_tripleTotal_ra R (Graded.CDerOn.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hR hR' h).1 hPre

end Closed

/-! ## (RA-E) -/

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

variable {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hSg hAx

/-- **(RA-E), with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes on the RA machine. -/
theorem Graded.CDerOn.ctxEq_inner_ra (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (h : Graded.CDerOn Sg 𝓔 Ax Rl (.eqReg false L r r' P)) :
    R.CtxEq T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  RAV.Over.ctxEq_iff.2 (Graded.CDerOn.ctxEq_inner (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hAx h𝓔 h)

omit [Nonempty T.Fml] hSg in
/-- The equality of pools of a model with an RA machine over its machine of threads satisfies
every law, those of threads and locks too (`Ref.poolThreadLaws`), if the two sides of each axiom
are equal at the type when they are valid. -/
theorem Graded.sat_eqPool_ra : (eqPool (T := T) R).SatGraded (effStd R) 𝓔 Ax true :=
  Graded.proof_sat_eqPool_ra R hAx

/-- **(RA-E), with the laws of threads.**  An equation of regions derived with the laws of threads
and locks is an equality by programs with holes on the RA machine.  If `Rl true` has the rule
`det`, or `fix-unif`, the equality of pools is to have what the rule asks; nothing is asked for
the laws. -/
theorem Graded.CDerOn.ctxEq_thr_ra (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (hDet : Rl true .det → (eqPool (T := T) R).DetSound9BA (effStd R))
    (hU : Rl true .fixUnif → (eqPool (T := T) R).Unif)
    (h : Graded.CDerOn Sg 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  RAV.Over.ctxEq_iff.2 (Graded.CDerOn.ctxEq_thr _ _ _ _ hSg hAx h𝓔 (fun _ => Graded.sat_eqPool_ra R @hAx) hDet hU h)

end Eq

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

section Std

variable {𝓔 : Graded.CEffAlg (Std.thrD16 𝔸)} {Ax : CAx9BA (Std.thrD16 𝔸)}
  {Rl : Bool → CRuleD16 → Prop}

/-- **(RA-T1′) at the standard model, partial mode**: a closed program typed from the
specifications of the standard actions, on the RA machine `overT 𝔸`. -/
theorem Graded.run_triple_std (h𝓔 : 𝓔.ActValid) (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostD16 Q (Obs.obs ⊤ ∅)) ∅)) :=
  Graded.CDerOn.run_triple_ra (overT 𝔸) Std.specs_validD16 h𝓔 hR hR' h hPre

/-- **(RA-T1′) at the standard model, total mode.** -/
theorem Graded.run_tripleTotal_std (h𝓔 : 𝓔.ActValid) (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsAD16 (Std.thrD16 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostTD16 Q) ∅)) :=
  Graded.CDerOn.run_tripleTotal_ra (overT 𝔸) Std.specs_validD16 h𝓔 hR hR' h hPre

/-- **(RA-E) at the standard model**: an equation of regions derived with no law of threads from
the specifications of the standard actions is an equality by programs with holes on the RA
machine `overT 𝔸`, if the two sides of each axiom are equal at the type when they are valid. -/
theorem Graded.ctxEq_inner_std (h𝓔 : 𝓔.ActValid)
    (hAx : ∀ {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy}
      {L : LTyRD16 (Std.thrD16 𝔸).parts Γ l} {s s' : CTm9BA (Std.thrD16 𝔸) Γ ξ l .reg}
      {P : CAssnD16 (Std.thrD16 𝔸) Γ},
      Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyRD16 (Std.thrD16 𝔸).parts Γ l}
    {r r' : CTm9BA (Std.thrD16 𝔸) Γ ξ l .reg} {P : CAssnD16 (Std.thrD16 𝔸) Γ}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl (.eqReg false L r r' P)) :
    (overT 𝔸).CtxEq (Std.thrD16 𝔸).sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  Graded.CDerOn.ctxEq_inner_ra (overT 𝔸) Std.specs_validD16 hAx h𝓔 h

/-- **(RA-E) at the standard model, with the laws of threads and locks**: an equation of regions
derived from the specifications, the effects and the heap equations of the standard model, with
the laws of threads and locks, is an equality by programs with holes on the RA machine `overT 𝔸`.
If `Rl true` has the rule `det`, or `fix-unif`, the equality of pools is to have what the rule
asks. -/
theorem Graded.ctxEq_thr_std
    (hDet : Rl true .det → (Std.poolEqD16 𝔸).DetSound9BA (Std.effSemD16 𝔸))
    (hU : Rl true .fixUnif → (Std.poolEqD16 𝔸).Unif)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyRD16 (Std.thrD16 𝔸).parts Γ l}
    {r r' : CTm9BA (Std.thrD16 𝔸) Γ ξ l .reg} {P : CAssnD16 (Std.thrD16 𝔸) Γ}
    (h : Graded.CDerOn (Std.specsD16 𝔸) (Std.Graded.eff 𝔸) (Std.ax9BA 𝔸) Rl (.eqReg true L r r' P)) :
    (overT 𝔸).CtxEq (Std.thrD16 𝔸).sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  Over.ctxEq_iff.2 (Std.Graded.CEq.ctxEq_std hDet hU h)

end Std

end RAV

end SSA
