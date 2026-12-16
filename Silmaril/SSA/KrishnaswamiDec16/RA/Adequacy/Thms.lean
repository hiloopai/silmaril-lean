module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Adequacy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.Adequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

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
  {r : CTmD16 T [] (.arr A) .reg} {Pre : Set W}

/-- **(RA-T1′) for a valid region, in the partial mode.**  From a memory `m` and a view that is
current for the part of `m` over a state of `Pre`, which as a part with `obs(⊤, ∅)` is in `P`: no
run of the RA pool faults, so there is no race, and each exit is, erased, an outcome where every
thread has ended and the main thread has a part of `Q`. -/
theorem CValidRegD16.run_triple_ra (hr : CValidRegD16 (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTriple (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidRegD16.proof_run_triple_ra R hr hPre

/-- **(RA-T1′) for a valid region, in the total mode.**  The stoup is `(x : A) ⇒ obs(⊤, ∅) ∗ Q`.
Moreover no run of the RA pool is infinite and none ends in a deadlock. -/
theorem CValidRegTD16.run_tripleTotal_ra
    (hr : CValidRegTD16 (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotal (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostTD16 Q)) :=
  CValidRegTD16.proof_run_tripleTotal_ra R hr hPre

/-- (RA-T1′) for a region that is valid in the RA model (`RValidReg`, `RA/Typed.lean`). -/
theorem RValidReg.run_triple_ra
    (hr : RValidReg R (.arr A Q φ) (fun γ => r.den γ) (fun γ => P.sat γ))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTriple (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidRegD16.run_triple_ra R ((rValidReg_iff R).1 hr) hPre

/-- (RA-T1′) in the total mode for a region that is valid in the RA model (`RValidRegT`). -/
theorem RValidRegT.run_tripleTotal_ra
    (hr : RValidRegT R (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) (fun γ => r.den γ)
      (fun γ => P.sat γ))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotal (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostTD16 Q)) :=
  CValidRegTD16.run_tripleTotal_ra R ((rValidRegT_iff R).1 hr) hPre

variable {Sg : SpecsD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} {Rl : Bool → CRuleD16 → Prop} {ε : 𝓔.E []}

/-- (RA-T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOnD16.run_triple_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOnD16 Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTriple (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CValidRegD16.run_triple_ra R (CDerOnD16.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg hR hR' h).1 hPre

/-- (RA-T1′) for a derivable judgement, in the total mode, without `eq-effect`. -/
theorem CDerOnD16.run_tripleTotal_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOnD16 Sg 𝓔 Ax Rl (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotal (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) Pre
      (Machine.plus (exitPostTD16 Q)) :=
  CValidRegTD16.run_tripleTotal_ra R (CDerOnD16.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg hR hR' h).1 hPre

end Closed

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}

/-- **(RA-E) for regions.**  Two valid regions whose pools show the same at each part of the
precondition, for every environment, are equal by programs with holes on the RA machine. -/
theorem PoolEqAtD16.ctxEq_ra (hv : CValidRegD16 L r P) (hv' : CValidRegD16 L r' P)
    (h : PoolEqAtD16 r r' P) : R.CtxEq T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  RAV.Over.ctxEq_iff.2 (PoolEqAtD16.ctxEq (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hv hv' h)

/-- An equation that holds of the equality of pools is an equality by programs with holes on the
RA machine. -/
theorem CEqRegD16.ctxEq_ra (h : CEqRegD16 (eqPool (T := T) R) L r r' P) :
    R.CtxEq T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  RAV.Over.ctxEq_iff.2 (CEqRegD16.ctxEq _ _ _ _ h)

variable {Sg : SpecsD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → TEqAtD16 L s s' P)

include hSg hAx

/-- **(RA-E), with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes on the RA machine. -/
theorem CDerOnD16.ctxEq_inner_ra {Rl : Bool → CRuleD16 → Prop}
    (h : CDerOnD16 Sg 𝓔 Ax Rl (.eqReg false L r r' P)) :
    R.CtxEq T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  RAV.Over.ctxEq_iff.2 (CDerOnD16.ctxEq_inner (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hAx h)

/-- **(RA-E), with the laws of threads**, under the hypotheses of (T3) on the equality of
pools. -/
theorem CDerOnD16.ctxEq_thr_ra {Rl : Bool → CRuleD16 → Prop}
    (hLaw : Rl true .law → (eqPool (T := T) R).Sat (effStd R) 𝓔 Ax true)
    (hDet : Rl true .det → (eqPool (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (eqPool (T := T) R).Unif)
    (h : CDerOnD16 Sg 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  RAV.Over.ctxEq_iff.2 (CDerOnD16.ctxEq_thr _ _ _ _ hSg hAx hLaw hDet hU h)

end Eq

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

section Std

variable {𝓔 : CEffAlgD16 (Std.thrD16 𝔸)} {Ax : CAxD16 (Std.thrD16 𝔸)}
  {Rl : Bool → CRuleD16 → Prop}

/-- **(RA-T1′) at the standard model, partial mode**: a closed program typed from the
specifications of the standard actions, on the RA machine `overT 𝔸`. -/
theorem run_triple_std (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTmD16 (Std.thrD16 𝔸) [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnD16 (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTriple (St.init (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env []))))
      Pre (Machine.plus (exitPostD16 Q (Obs.obs ⊤ ∅))) :=
  CDerOnD16.run_triple_ra (overT 𝔸) Std.specs_validD16 hR hR' h hPre

/-- **(RA-T1′) at the standard model, total mode.** -/
theorem run_tripleTotal_std (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTmD16 (Std.thrD16 𝔸) [] (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOnD16 (Std.specsD16 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsAD16 (Std.thrD16 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotal
      (St.init (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env []))))
      Pre (Machine.plus (exitPostTD16 Q)) :=
  CDerOnD16.run_tripleTotal_ra (overT 𝔸) Std.specs_validD16 hR hR' h hPre

/-- **(RA-E) at the standard model**: an equation of regions derived with no law of threads from
the specifications of the standard actions is an equality by programs with holes on the RA
machine `overT 𝔸`, if the two sides of each axiom are equal at the type when they are valid. -/
theorem ctxEq_inner_std
    (hAx : ∀ {Γ : Ctx Std.sigD16} {l : Std.sigD16.LTy} {L : LTyRD16 (Std.thrD16 𝔸).parts Γ l}
      {s s' : CTmD16 (Std.thrD16 𝔸) Γ l .reg} {P : CAssnD16 (Std.thrD16 𝔸) Γ},
      Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → TEqAtD16 L s s' P)
    {Γ : Ctx Std.sigD16} {l : Std.sigD16.LTy} {L : LTyRD16 (Std.thrD16 𝔸).parts Γ l}
    {r r' : CTmD16 (Std.thrD16 𝔸) Γ l .reg} {P : CAssnD16 (Std.thrD16 𝔸) Γ}
    (h : CDerOnD16 (Std.specsD16 𝔸) 𝓔 Ax Rl (.eqReg false L r r' P)) :
    (overT 𝔸).CtxEq (Std.thrD16 𝔸).sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  CDerOnD16.ctxEq_inner_ra (overT 𝔸) Std.specs_validD16 hAx h

end Std

end RAV

end SSA
