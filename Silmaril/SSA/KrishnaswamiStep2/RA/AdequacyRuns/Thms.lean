module

public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.AdequacyRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyInst.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.Cons.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.SafetyRunsErase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/AdequacyRuns.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

variable {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}
  {ε : 𝓔.E []}

/-- **(RA-T1′) for a derivable judgement, in the partial mode, from the soundness on runs.**  With
any set of rules: `eq-effect` is subsumption, and `ro-inv` is a rule of the partial mode.  The
hypotheses are those of `CDerOn.sound_ra`. -/
theorem CDerOn.run_triple_ra (E : Bool → EqSemRuns T)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vccc6d3b1.Ref.raRuns_run_triple_ra R
    (CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN hRoT h).1 hPre

/-- **(RA-T1′) for a derivable judgement, in the total mode, from the soundness on runs.**  The
total mode has the relation of today in `V63e9a0d7.Ref.raRunsSafety`, so this is `CValidRegT.run_tripleTotal_ra`
at what the soundness on runs gives. -/
theorem CDerOn.run_tripleTotal_ra [Nonempty T.Fml] (E : Bool → EqSemRuns T)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra R ((raTot_validReg_sc R).1
    (CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN hRoT h).1) hPre

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(RA-T1′) at the standard model, partial mode, from the soundness on runs**, for any effect
algebra, axioms and equalities on runs with the hypotheses of `sound_ra_std_ofLaws`. -/
theorem run_triple_std_ofLaws {𝓔 : Ref.CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)}
    (E : Bool → EqSemRuns (Designated.SC.Std.thr 𝔸)) {Rl : Bool → CRuleD16 → Prop}
    (h𝓔 : 𝓔.ActValid)
    (hLaw : ∀ b, Rl b .law → SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (Designated.SC.Std.thr 𝔸)) .tot)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vccc6d3b1.Ref.raRuns_run_triple_ra (T := Designated.SC.Std.thr 𝔸) (overT 𝔸) (sound_ra_std_ofLaws E h𝓔 hLaw hLe hDet hU hUN hRoT h).1 hPre

theorem run_triple_std {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (Designated.SC.Std.poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (Designated.SC.Std.thr 𝔸)) .tot)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : (SC.Std.eff 𝔸).E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vccc6d3b1.Ref.raRuns_run_triple_ra (T := Designated.SC.Std.thr 𝔸) (overT 𝔸) (sound_ra_std hU hRoT h).1 hPre

/-- **The same at a set of rules without `fix-unif` and without `ro-inv`**: no hypothesis.  The
set may have `eq-effect`, which `run_triple_std_seg` excludes: a region typed by subsumption along an
equation has the end theorem on the RA machine. -/
theorem run_triple_std_noRo {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, ¬ Rl b .fixUnif) (hRo : ∀ b, ¬ Rl b .roInv)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : (SC.Std.eff 𝔸).E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  run_triple_std (fun b h => absurd h (hU b)) (fun b h => absurd h (hRo b)) h hPre

/-- **(RA-T1′) at the standard model, total mode, from the soundness on runs**: the conclusion of
`run_tripleTotal_std_seg`, for a derivation with any set of rules, with the two hypotheses of
`run_triple_std`. -/
theorem run_tripleTotal_std {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (Designated.SC.Std.poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (Designated.SC.Std.thr 𝔸)) .tot)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : (SC.Std.eff 𝔸).E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (Designated.SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra (T := Designated.SC.Std.thr 𝔸) (overT 𝔸) ((raTot_validReg_sc (T := Designated.SC.Std.thr 𝔸) (overT 𝔸)).1
    (sound_ra_std hU hRoT h).1) hPre

end RAV

end SSA.Vff77e904
