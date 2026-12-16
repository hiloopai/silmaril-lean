module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.Adequacy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.RA.Adequacy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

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

omit [Nonempty T.Fml] in
/-- A valid closed region is safe with each part of its precondition, for the postcondition of
the main thread, and it does not stop its thread. -/
theorem _root_.SSA.Designated.SC.CValidReg.safeD_exit (hr : CValidReg (.arr A Q φ) r P) {h : W}
    (hh : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    I.Mt.SafeDRev T.sem (fun _ => exitPost Q (Obs.obs ⊤ ∅)) (fun _ => ∅) (supp h)
      (r.den (PUnit.unit : I.env [])) ((h, emp) : Part 𝔸 W T.Fml) :=
  _root_.SSA.Designated.SC.CValidReg.proof_safeD_exit hr hh

omit [Nonempty T.Fml] in
/-- A valid closed region is safe with each part of its precondition, as a tree of the pool that
does not stop its thread. -/
theorem _root_.SSA.Designated.SC.CValidReg.safeRet (hr : CValidReg (.arr A Q φ) r P) {h : W}
    (hh : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    Pool.SafeRetRev I.Mt T.sem (supp h) (r.den (PUnit.unit : I.env []))
      ((h, emp) : Part 𝔸 W T.Fml) :=
  safeD_univ (hr.safeD_exit hh)

omit [Nonempty T.Fml] in
/-- A region that is valid in the total mode, with the stoup `(x : A) ⇒ obs(⊤, ∅) ∗ Q`, is safe
with each part of its precondition, for the postcondition of the main thread in the total
mode. -/
theorem _root_.SSA.Designated.SC.CValidRegT.safeD_exit
    (hr : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P) {h : W}
    (hh : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    I.Mt.SafeDRev T.sem (fun _ => exitPostT Q) (fun _ => ∅) (supp h)
      (r.den (PUnit.unit : I.env [])) ((h, emp) : Part 𝔸 W T.Fml) :=
  _root_.SSA.Designated.SC.CValidRegT.proof_safeD_exit hr hh

/-- **(RA-T1′) for a valid region, in the partial mode, in the RA form.**  From a memory `p · g`
at a view `V` that is current for `p`, with the erasure of `p` a state of `Pre`, which as a part
with `obs(⊤, ∅)` is in `P`: no run of the RA pool faults, so there is no race, and each exit is
an outcome `νB. (x, V', p' · g)` where every thread has ended, the frame `g` is the same memory,
the view `V'` of the main thread is above `V`, and `p'` has a part `pm` with `(x, V', pm)` in the
lift of the postcondition of the main thread: `V'` is current for `pm`, whose erasure is in
`Q`. -/
theorem _root_.SSA.Designated.SC.CValidReg.run_triple_ra (hr : CValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  RAV.safeD_poolTripleV (sem := T.sem)
    fun h hh => ⟨supp h, subset_rfl, hr.safeD_exit (hPre h hh)⟩

omit [Nonempty T.Fml] in
/-- A valid closed region, run by the RA pool, keeps the frame as a memory: from `p · g` at a
view that is current for `p`, with the erasure of `p` a state of `Pre`, each run that exits ends
in a memory `p' · g`. -/
theorem _root_.SSA.Designated.SC.CValidReg.exits_frame_ra (hr : CValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m m' : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) {B : Finset 𝔸} {x : I.ty A}
    (hex : RAV.RPoolExits R.MR
      (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m B x m') :
    ∃ p', Join p' g m' :=
  RAV.safeRet_exits_sub (sem := T.sem) (hr.safeRet (hPre _ hp)) hj hcur hex

/-- **(RA-T1′) for a valid region, in the total mode.**  The stoup is `(x : A) ⇒ obs(⊤, ∅) ∗ Q`.
Moreover no run of the RA pool is infinite and none ends in a deadlock. -/
theorem _root_.SSA.Designated.SC.CValidRegT.run_tripleTotal_ra
    (hr : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  RAV.safeD_poolTripleTotalV (sem := T.sem)
    (fun h hh => ⟨supp h, subset_rfl, hr.safeD_exit (hPre h hh)⟩)
    (CValidRegT.run_tripleTotal (mach_equivariant_of_over R) R.sc_w1 hr hPre)

/-- (RA-T1′) for a region that is valid in the RA model (`RValidReg`, `RA/Typed.lean`). -/
theorem RValidReg.run_triple_ra
    (hr : RValidReg R (.arr A Q φ) (fun γ => r.den γ) (fun γ => P.sat γ))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  CValidReg.run_triple_ra R ((rValidReg_iff R).1 hr) hPre

/-- (RA-T1′) in the total mode for a region that is valid in the RA model (`RValidRegT`). -/
theorem RValidRegT.run_tripleTotal_ra
    (hr : RValidRegT R (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) (fun γ => r.den γ)
      (fun γ => P.sat γ))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra R ((rValidRegT_iff R).1 hr) hPre

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}
    {ε : 𝓔.E []}

/-- (RA-T1′) for a derivable judgement, in the partial mode, without `eq-effect`. -/
theorem CDerOn.run_triple_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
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
    (h : CDerOn Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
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
    (h : CDerOn Sg 𝓔 Ax Rl (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra R (CDerOn.valid_std (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hR hR' h).1 hPre

end Closed

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- **(RA-E) for regions.**  Two valid regions whose pools show the same at each part of the
precondition, for every environment, are equal by programs with holes on the RA machine. -/
theorem _root_.SSA.Designated.SC.PoolEqAt.ctxEq_ra (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAt r r' P) : R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (PoolEqAt.ctxEq (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hv hv' h)

/-- An equation that holds of the equality of pools is an equality by programs with holes on the
RA machine. -/
theorem _root_.SSA.Designated.SC.CEqReg.ctxEq_ra (h : CEqReg (eqPool (T := T) R) L r r' P) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (CEqReg.ctxEq _ _ _ _ h)

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hSg hAx

/-- **(RA-E), with no law of threads.**  An equation of regions that is derived with no law of
threads, with any rules, is an equality by programs with holes on the RA machine. -/
theorem CDerOn.ctxEq_inner_ra (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (h : CDerOn Sg 𝓔 Ax Rl (.eqReg false L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (CDerOn.ctxEq_inner (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hAx h𝓔 h)

omit [Nonempty T.Fml] hSg in
/-- The equality of pools of a model with an RA machine over its machine of threads satisfies
every law, those of threads and locks too (`Ref.poolThreadLaws`), if the two sides of each axiom
are equal at the type when they are valid. -/
theorem sat_eqPool_ra : (eqPool (T := T) R).Sat (effStd R) 𝓔 Ax true :=
  proof_sat_eqPool_ra R hAx

/-- **(RA-E), with the laws of threads.**  An equation of regions derived with the laws of threads
and locks is an equality by programs with holes on the RA machine.  If `Rl true` has the rule
`det`, or `fix-unif`, the equality of pools is to have what the rule asks; nothing is asked for
the laws. -/
theorem CDerOn.ctxEq_thr_ra (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (hDet : Rl true .det → (eqPool (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (eqPool (T := T) R).Unif)
    (h : CDerOn Sg 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (CDerOn.ctxEq_thr _ _ _ _ hSg hAx h𝓔
    (fun _ => sat_eqPool_ra R @hAx) hDet hU h)

end Eq

end Ref

/-! ## The standard model -/

namespace RAV

open _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

section Std

variable {𝓔 : CEffAlg (SC.Std.thr 𝔸)} {Ax : CAx (SC.Std.thr 𝔸)}
  {Rl : Bool → CRuleD16 → Prop}

/-- **(RA-T1′) at the standard model, partial mode**: a closed program typed from the
specifications of the standard actions, on the RA machine `overT 𝔸`. -/
theorem run_triple_std (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  CDerOn.run_triple_ra (overT 𝔸) SC.Std.specs_valid h𝓔 hR hR' h hPre

/-- **(RA-T1′) at the standard model, total mode.** -/
theorem run_tripleTotal_std (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsA (SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  CDerOn.run_tripleTotal_ra (overT 𝔸) SC.Std.specs_valid h𝓔 hR hR' h hPre

/-- **(RA-E) at the standard model**: an equation of regions derived with no law of threads from
the specifications of the standard actions is an equality by programs with holes on the RA
machine `overT 𝔸`, if the two sides of each axiom are equal at the type when they are valid. -/
theorem ctxEq_inner_std (h𝓔 : 𝓔.ActValid)
    (hAx : ∀ {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy}
      {L : LTyR (SC.Std.thr 𝔸).parts Γ l} {s s' : CTm (SC.Std.thr 𝔸) Γ ξ l .reg}
      {P : CAssn (SC.Std.thr 𝔸) Γ},
      Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyR (SC.Std.thr 𝔸).parts Γ l}
    {r r' : CTm (SC.Std.thr 𝔸) Γ ξ l .reg} {P : CAssn (SC.Std.thr 𝔸) Γ}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl (.eqReg false L r r' P)) :
    (overT 𝔸).CtxEq (SC.Std.thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CDerOn.ctxEq_inner_ra (overT 𝔸) SC.Std.specs_valid hAx h𝓔 h

/-- **(RA-E) at the standard model, with the laws of threads and locks**: an equation of regions
derived from the specifications, the effects and the heap equations of the standard model, with
the laws of threads and locks, is an equality by programs with holes on the RA machine `overT 𝔸`.
If `Rl true` has the rule `det`, or `fix-unif`, the equality of pools is to have what the rule
asks. -/
theorem ctxEq_thr_std
    (hDet : Rl true .det → (SC.Std.poolEq 𝔸).DetSound (SC.Std.effSem 𝔸))
    (hU : Rl true .fixUnif → (SC.Std.poolEq 𝔸).Unif)
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy} {L : LTyR (SC.Std.thr 𝔸).parts Γ l}
    {r r' : CTm (SC.Std.thr 𝔸) Γ ξ l .reg} {P : CAssn (SC.Std.thr 𝔸) Γ}
    (h : CDerOn (SC.Std.specs 𝔸) (SC.Std.eff 𝔸) (SC.Std.ax 𝔸) Rl (.eqReg true L r r' P)) :
    (overT 𝔸).CtxEq (SC.Std.thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Over.ctxEq_iff.2 (Std.CEq.ctxEq_std hDet hU h)

end Std

end RAV

end SSA.Designated
