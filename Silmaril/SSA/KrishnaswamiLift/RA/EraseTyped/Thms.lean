module

public import Silmaril.SSA.KrishnaswamiStep2.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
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

variable (R : RAV.Over I.Mt Mem) (hG : RAV.RStutters R.MR I.toInterpretation.IsGhost)

include hG

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}
    {ε : 𝓔.E []}

/-- With stuttering ghost actions, erasure preserves outcomes and both trees are fault-free. -/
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
  Vff77e904.Ref.CDerOn.outR_er_ra R hG hSg h𝓔 hA1 hR hR' h.toPrevious hPre hp hcur hj

/-- Erasing a partial typing preserves its triple on the RA machine with ghost actions. -/
theorem CDerOn.run_triple_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vff77e904.Ref.CDerOn.run_triple_er_ra R hG hSg h𝓔 hA1 hR hR' h.toPrevious hPre

/-- Erasing a total typing preserves its total triple under ghost stuttering. -/
theorem CDerOn.run_tripleTotal_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg.lift 𝓔 Ax Rl (.reg .tot (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (r.erased.tree T (I.cenv .nil (PUnit.unit : I.env []))))
      (R.upPre Pre) (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  Vff77e904.Ref.CDerOn.run_tripleTotal_er_ra R hG hSg h𝓔 hA1 hR hR' h.toPrevious hPre

end Closed

end Ref

namespace RAV

open Designated.SC.Std (thr specs model)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Std

variable {𝓔 : CEffAlg (thr 𝔸)} {Ax : CAx (thr 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- Compare annotated and erased trees on the standard RA machine with ghost actions. -/
theorem outR_er_std (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m =
      outR (overT 𝔸).MR
        (St.init (r.erased.tree (thr 𝔸)
          ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (r.erased.tree (thr 𝔸)
          ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))), Views.init V) m :=
  Vff77e904.RAV.outR_er_std h𝓔 hA1 hR hR' h.toPrevious hPre hp hcur hj

/-- Standard partial triple after erasure, retaining the machine with ghost actions. -/
theorem run_triple_er_std (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV
      (St.init (r.erased.tree (thr 𝔸)
        ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vff77e904.RAV.run_triple_er_std h𝓔 hA1 hR hR' h.toPrevious hPre

/-- Standard total triple after erasure, retaining the machine with ghost actions. -/
theorem run_tripleTotal_er_std (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (r.erased.tree (thr 𝔸)
        ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  Vff77e904.RAV.run_tripleTotal_er_std h𝓔 hA1 hR hR' h.toPrevious hPre

/-- Compare annotated outcomes with the executable tree on the machine without ghost actions. -/
theorem outR_er_mach_std (h𝓔 : 𝓔.ActValid) (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg)
    (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m =
      outR (mach 𝔸)
        (St.init (r.erased.den₀ (thr 𝔸)
          ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (mach 𝔸)
        (St.init (r.erased.den₀ (thr 𝔸)
          ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))), Views.init V) m :=
  Vff77e904.RAV.outR_er_mach_std h𝓔 hA1 hR hR' h.toPrevious hPre hp hcur hj

/-- Standard partial triple on the machine without ghost actions. -/
theorem run_triple_er_mach_std (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    RPoolTripleV (mach 𝔸)
      (St.init (r.erased.den₀ (thr 𝔸)
        ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))))
      ((over 𝔸).upPre Pre) (plusR ((over 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  Vff77e904.RAV.run_triple_er_mach_std h𝓔 hA1 hR hR' h.toPrevious hPre

/-- Standard total triple on the machine without ghost actions. -/
theorem run_tripleTotal_er_mach_std (h𝓔 : 𝓔.ActValid)
    (hA1 : ∀ b, Rl b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
    {r : CTm (thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (specs 𝔸).lift 𝓔 Ax Rl
      (.reg .tot (.arr A ((Designated.Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (model 𝔸).env [])) :
    RPoolTripleTotalV (mach 𝔸)
      (St.init (r.erased.den₀ (thr 𝔸)
        ((model 𝔸).cenv .nil (PUnit.unit : (model 𝔸).env []))))
      ((over 𝔸).upPre Pre) (plusR ((over 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  Vff77e904.RAV.run_tripleTotal_er_mach_std h𝓔 hA1 hR hR' h.toPrevious hPre

end Std

end RAV

end SSA.V2cf150ea
