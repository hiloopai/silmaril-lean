module

public import Silmaril.SSA.KrishnaswamiRelabelSound.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageEraseRun.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Adequacy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.RA.EraseTyped

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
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

/-- RA ghost stuttering at the interpretation-level predicate. -/
theorem Over.withGhostT_rstutters (R₀ : RAV.Over I.mach Mem) :
    RAV.RStutters (R₀.withGhostT (SSA.Ref.TyDen I.base)).MR I.toInterpretation.IsGhost :=
  Over.proof_withGhostT_rstutters R₀

variable (R : RAV.Over I.Mt Mem) (hG : RAV.RStutters R.MR I.toInterpretation.IsGhost)

include hG

/-- **Erasure on the RA machine.**  If no run of the RA pool on a term faults from the views `𝒱`
and the memory `m`, the RA pool has the same `out` on the term and on its erasure, from `𝒱` and
`m`; and no run on the erasure faults.  Nothing is asked of the term but that: no typing. -/
theorem CTm.outR_er_of_not_faults {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg)
    (γ : I.env Γ) (𝒱 : RAV.Views 𝔸) {m : Mem}
    (hnf : ¬ RAV.RPoolFaults R.MR (St.init (Tree.forget (r.den γ)), 𝒱) m) :
    RAV.outR R.MR (St.init (Tree.forget (r.den γ)), 𝒱) m =
        RAV.outR R.MR (St.init (r.erased.tree T (I.cenv ξ γ)), 𝒱) m ∧
      ¬ RAV.RPoolFaults R.MR (St.init (r.erased.tree T (I.cenv ξ γ)), 𝒱) m :=
  RAV.outR_eq_of_perases R.equivariant hG (Designated.Ref.CTm.perases_erased r γ) 𝒱 hnf

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

/-- **Erasure on the RA machine, for a valid closed region.**  From a memory `p · g` at a view
that is current for `p`, with the erasure of `p` a state of `Pre`: the region and its erasure
have the same `out_RA`, and neither faults. -/
theorem _root_.SSA.Vff77e904.SC.CValidReg.outR_er_ra (hr : CValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) :
    RAV.outR R.MR (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m =
        RAV.outR R.MR
          (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m :=
  have hnf := (CValidReg.run_triple_ra R hr hPre V p g m ⟨hp, hcur⟩ hj).1
  have h := CTm.outR_er_of_not_faults R hG r PUnit.unit (RAV.Views.init V) hnf
  ⟨h.1, hnf, h.2⟩

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}
    {ε : 𝓔.E []}

/-- Erasure on the RA machine for a derivable judgement, in the partial mode, without
`eq-effect`. -/
theorem CDerOn.outR_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) :
    RAV.outR R.MR (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m =
        RAV.outR R.MR
          (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m :=
  SC.CValidReg.outR_er_ra R hG (CDerOn.valid_std (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hA1 hR hR' h).1 hPre hp
    hcur hj

/-- (RA-T1′) for the erasure of a closed program with a derivable judgement, in the partial mode,
without `eq-effect`. -/
theorem CDerOn.run_triple_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (CDerOn.run_triple_ra_seg R hSg h𝓔 hA1 hR hR' h hPre).erases hG (Designated.Ref.CTm.perases_erased r PUnit.unit)

/-- (RA-T1′) for the erasure of a closed program with a derivable judgement, in the total mode,
without `eq-effect`. -/
theorem CDerOn.run_tripleTotal_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env []))))
      (R.upPre Pre) (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  (CDerOn.run_tripleTotal_ra_seg R hSg h𝓔 hA1 hR hR' h hPre).erases hG (Designated.Ref.CTm.perases_erased r PUnit.unit)

end Closed

end Ref

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem overT_rstutters : RStutters (overT 𝔸).MR (Designated.SC.Std.model 𝔸).toInterpretation.IsGhost :=
  Ref.Over.withGhostT_rstutters (I := Designated.SC.Std.model 𝔸) (over 𝔸)

section Std

variable {𝓔 : Ref.CEffAlg (Designated.SC.Std.thr 𝔸)} {Ax : CAx (Designated.SC.Std.thr 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- **Erasure on the RA machine, at the standard model**: a closed program typed from the
specifications of the standard actions, and its erasure, have the same `out_RA` on `overT 𝔸`,
from a memory `p · g` at a view that is current for `p`, with the erasure of `p` a state of the
precondition; and neither faults. -/
theorem outR_er_std (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))), Views.init V) m =
      outR (overT 𝔸).MR
        (St.init (r.erased.tree (Designated.SC.Std.thr 𝔸)
          ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (r.erased.tree (Designated.SC.Std.thr 𝔸)
          ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))), Views.init V) m :=
  CDerOn.outR_er_ra (overT 𝔸) overT_rstutters Designated.SC.Std.specs_valid h𝓔 hA1 hR hR' h hPre hp hcur hj

/-- **(RA-T1′) for the erasure, at the standard model, partial mode**: the erasure of a closed
program typed from the specifications of the standard actions has the triple of the program on
the RA machine `overT 𝔸`. -/
theorem run_triple_er_std (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV
      (St.init (r.erased.tree (Designated.SC.Std.thr 𝔸)
        ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  CDerOn.run_triple_er_ra (overT 𝔸) overT_rstutters Designated.SC.Std.specs_valid h𝓔 hA1 hR hR' h hPre

/-- **(RA-T1′) for the erasure, at the standard model, total mode**: moreover no run of the RA
pool on the erasure is infinite and none ends in a deadlock. -/
theorem run_tripleTotal_er_std (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (Designated.SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (r.erased.tree (Designated.SC.Std.thr 𝔸)
        ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  CDerOn.run_tripleTotal_er_ra (overT 𝔸) overT_rstutters Designated.SC.Std.specs_valid h𝓔 hA1 hR hR' h hPre

theorem outR_er_mach_std (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))), Views.init V) m =
      outR (mach 𝔸)
        (St.init (r.erased.den₀ (Designated.SC.Std.thr 𝔸)
          ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (mach 𝔸)
        (St.init (r.erased.den₀ (Designated.SC.Std.thr 𝔸)
          ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))), Views.init V) m :=
  have h := outR_er_std h𝓔 hA1 hR hR' h hPre hp hcur hj
  ⟨h.1.trans (RelabelSound.ETm.outR_den₀ (T := Designated.SC.Std.thr 𝔸) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl _ m), h.2.1,
    fun hF => h.2.2 ((RelabelSound.ETm.faults_den₀_iff (T := Designated.SC.Std.thr 𝔸) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl).2 hF)⟩

theorem run_triple_er_mach_std (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    RPoolTripleV (mach 𝔸)
      (St.init (r.erased.den₀ (Designated.SC.Std.thr 𝔸)
        ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((over 𝔸).upPre Pre) (plusR ((over 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (RelabelSound.ETm.poolTripleV_den₀_iff (T := Designated.SC.Std.thr 𝔸) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl).1
    (run_triple_er_std h𝓔 hA1 hR hR' h hPre)

/-- **(RA-T1′) for the erasure, on the RA machine with no ghost step, at the standard model,
total mode**: moreover no run of the RA pool on the erasure is infinite and none ends in a
deadlock. -/
theorem run_tripleTotal_er_mach_std (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (Designated.SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (Designated.SC.Std.thr 𝔸) []}
    {r : CTm (Designated.SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (Designated.SC.Std.specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (Designated.SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Designated.SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Designated.SC.Std.model 𝔸).env [])) :
    RPoolTripleTotalV (mach 𝔸)
      (St.init (r.erased.den₀ (Designated.SC.Std.thr 𝔸)
        ((Designated.SC.Std.model 𝔸).cenv .nil (PUnit.unit : (Designated.SC.Std.model 𝔸).env []))))
      ((over 𝔸).upPre Pre) (plusR ((over 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  (RelabelSound.ETm.poolTripleTotalV_den₀_iff (T := Designated.SC.Std.thr 𝔸) r.erased _ RelabelSound.RAV.overT_restrict_ghostIncl).1
    (run_tripleTotal_er_std h𝓔 hA1 hR hR' h hPre)

end Std

end RAV

end SSA.Vff77e904
