module

public import Silmaril.SSA.KrishnaswamiRunOrder.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiRAErasedRuns.RA.SafetyRunsErase.Thms
public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.PoolAdequacy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRAEndRuns.RA.AdequacyRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/AdequacyRuns.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vccc6d3b1

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC SSA.V63e9a0d7.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : SSA.RAV.Over I.Mt Mem)

variable {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

omit [NomSepAlg 𝔸 Mem] in
/-- Specialize the region judgment to empty tokens and the full observation. -/
theorem scRuns_validRuns_exit (hr : (scRuns T).ValidReg (.arr A Q φ) r P) {h : W}
    (hh : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    Pool.ValidRuns I.Mt T.sem (fun _ => exitPost Q (Obs.obs ⊤ ∅)) (fun _ => ∅) (supp h)
      (r.den (PUnit.unit : I.env [])) ((h, emp) : Part 𝔸 W T.Fml) :=
  proof_scRuns_validRuns_exit hr hh

/-- A valid closed SC region yields the native RA triple for any machine over its model. -/
theorem scRuns_run_triple_ra (hr : (scRuns T).ValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (SSA.RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  SSA.RAV.validRuns_poolTripleV (sem := T.sem)
    fun h hh => ⟨supp h, subset_rfl, scRuns_validRuns_exit hr (hPre h hh)⟩

/-- Use the partial RA interpretation on erased runs as the region premise. -/
theorem raRuns_run_triple_ra (hr : (raRuns R T).ValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (SSA.RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  scRuns_run_triple_ra R ((raRuns_validReg_sc R).1 hr) hPre

/-- Each original return memory retains the entire physical frame. -/
theorem scRuns_exits_frame_ra (hr : (scRuns T).ValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m m' : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) {B : Finset 𝔸} {x : I.ty A}
    (hex : SSA.RAV.RPoolExits R.MR
      (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), SSA.RAV.Views.init V) m B x m') :
    ∃ p', Join p' g m' :=
  SSA.RAV.validRuns_exits_sub (sem := T.sem) (scRuns_validRuns_exit hr (hPre _ hp)) subset_rfl hj
    hcur hex

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → SSA.Ref.CRuleD16 → Prop}
  {ε : 𝓔.E []}

/-- Obtain the partial triple from a derivation under the run-order hypotheses. -/
theorem CDerOn.run_triple_ra_runs (E : Bool → EqSemRuns T)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → V4b3f8f5b.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (SSA.RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  raRuns_run_triple_ra R
    (SSA.Ref.CDerOn.sound_ra_order_runs R E hSg h𝓔 hnb hLaw hLe hDet hU hUN hRoT h).1 hPre

/-- Obtain the total triple with the full observation at return and an inhabited formula type. -/
theorem CDerOn.run_tripleTotal_ra_runs [Nonempty T.Fml] (E : Bool → EqSemRuns T)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hLaw : ∀ b, Rl b .law → V4b3f8f5b.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax Rl (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (SSA.RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra R ((raTot_validReg_sc R).1
    (SSA.Ref.CDerOn.sound_ra_order_runs R E hSg h𝓔 hnb hLaw hLe hDet hU hUN hRoT h).1) hPre

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open SSA.Vccc6d3b1.Ref SSA.RAV SSA.Designated.RAV SSA.Designated.SC.Std

/-- Standard partial adequacy with parameterized effects, equations and rules. -/
theorem run_triple_runs_std {𝓔 : CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)}
    (E : Bool → EqSemRuns (thr 𝔸)) {Rl : Bool → SSA.Ref.CRuleD16 → Prop}
    (h𝓔 : 𝓔.ActValid)
    (hLaw : ∀ b, Rl b .law → V4b3f8f5b.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (hLe : Rl false .eqEffectReg ∨ Rl false .eqEffectLab → (E false).InOrder)
    (hDet : ∀ b, Rl b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (hU : ∀ b, Rl b .fixUnif → (E b).Unif)
    (hUN : ∀ b, Rl b .fixUnifN → (E b).UnifN)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  raRuns_run_triple_ra (T := thr 𝔸) (overT 𝔸)
    (sound_ra_order_runs_std E h𝓔 hLaw hLe hDet hU hUN hRoT h).1 hPre

/-- For standard effects and laws the enabled rules ask only for Unif and total roInv. -/
theorem run_triple_runs_std_det {Rl : Bool → SSA.Ref.CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  raRuns_run_triple_ra (T := thr 𝔸) (overT 𝔸)
    (sound_ra_order_runs_std_det hU hRoT h).1 hPre

/-- Excluding fixUnif and roInv discharges both remaining rule premises. -/
theorem run_triple_runs_std_noRo {Rl : Bool → SSA.Ref.CRuleD16 → Prop}
    (hU : ∀ b, ¬ Rl b .fixUnif) (hRo : ∀ b, ¬ Rl b .roInv)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl (.reg .part (.arr A Q φ) r P ε))
    {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  run_triple_runs_std_det (fun b h => absurd h (hU b)) (fun b h => absurd h (hRo b)) h hPre

/-- Standard total adequacy using the total-mode relation and the returned observation. -/
theorem run_tripleTotal_runs_std_det {Rl : Bool → SSA.Ref.CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns 𝔸).Unif)
    (hRoT : ∀ b, Rl b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot (thr 𝔸)) .tot)
    {A : SSA.Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : (eff 𝔸).E []}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  CValidRegT.run_tripleTotal_ra (T := thr 𝔸) (overT 𝔸) ((raTot_validReg_sc (T := thr 𝔸) (overT 𝔸)).1
    (sound_ra_order_runs_std_det hU hRoT h).1) hPre

end RAV

end SSA.Vccc6d3b1

namespace SSA.Ref
export _root_.SSA.Vccc6d3b1.Ref
  (scRuns_validRuns_exit scRuns_run_triple_ra raRuns_run_triple_ra scRuns_exits_frame_ra)
end SSA.Ref

namespace SSA.Ref.CDerOn
export _root_.SSA.Vccc6d3b1.Ref.CDerOn (run_triple_ra_runs run_tripleTotal_ra_runs)
end SSA.Ref.CDerOn

namespace SSA.RAV
export _root_.SSA.Vccc6d3b1.RAV
  (run_triple_runs_std run_triple_runs_std_det run_triple_runs_std_noRo run_tripleTotal_runs_std_det)
end SSA.RAV
