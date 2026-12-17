module

public import Silmaril.SSA.KrishnaswamiEqEffect.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.RA.SafetyRunsErase.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.AdequacyRuns.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/RA/AdequacyRuns.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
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

theorem CDerOn.run_triple_ra (E : Bool → EqSemRuns T)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.toErasure.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vccc6d3b1.Ref.raRuns_run_triple_ra R
    (CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN h).1 hPre

theorem CDerOn.run_tripleTotal_ra [Nonempty T.Fml] (E : Bool → EqSemRuns T)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.toErasure.upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra R ((raTot_validReg_sc R).1
    (CDerOn.sound_ra R E hSg h𝓔 hnb hLaw hLe hDet hU hUN h).1) hPre

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem run_triple_std_ofLaws {𝓔 : Ref.CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)}
    (E : Bool → EqSemRuns (Designated.SC.Std.thr 𝔸)) {Rl : Bool → CRuleD16 → Prop}
    (h𝓔 : 𝓔.ActValid)
    (hLaw : ∀ b, Rl b .law → Vff77e904.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : ∀ b, Rl b .eqEffectReg ∨ Rl b .eqEffectLab → (E b).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b)) (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).toErasure.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vccc6d3b1.Ref.raRuns_run_triple_ra (T := Designated.SC.Std.thr 𝔸) (overT 𝔸) (sound_ra_std_ofLaws E h𝓔 hLaw hLe hDet hU hUN h).1 hPre

theorem run_triple_std {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (Designated.SC.Std.poolEqRuns 𝔸).Unif)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).toErasure.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vccc6d3b1.Ref.raRuns_run_triple_ra (T := Designated.SC.Std.thr 𝔸) (overT 𝔸) (sound_ra_std hU h).1 hPre

theorem run_triple_std_noRo {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, ¬ Rl b .fixUnif) (_hRo : ∀ b, ¬ Rl b .roInv)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).toErasure.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  run_triple_std (fun b h => absurd h (hU b)) h hPre

/-- Krishnaswami’s `48b69ab84aa82be441c36f6c24e1a5456d05460a` corollary.
Exclude full uniformity at both flags. Read-only and effect transfer remain available. -/
theorem run_triple_std_noUnif {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, ¬ Rl b .fixUnif)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).toErasure.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  run_triple_std (fun b h => absurd h (hU b)) h hPre

theorem run_tripleTotal_std {Rl : Bool → CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (Designated.SC.Std.poolEqRuns 𝔸).Unif)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : (Vff77e904.SC.Std.eff 𝔸).E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (Designated.SC.Std.ax 𝔸) Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (Designated.SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).toErasure.upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra (T := Designated.SC.Std.thr 𝔸) (overT 𝔸) ((raTot_validReg_sc (T := Designated.SC.Std.thr 𝔸) (overT 𝔸)).1
    (sound_ra_std hU h).1) hPre

end RAV

end SSA.Va743ddf4
