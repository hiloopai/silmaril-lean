module

public import Silmaril.SSA.Krishnaswami9BA.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiValidity.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.ErasePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Mem : Type} [NomSepAlg 𝔸 Mem]

variable (R : RAV.Over I.Mt Mem) (hG : RAV.RStutters R.MR I.IsGhost)

include hG

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
  {r : CTm9BA T [] .nil (.arr A) .reg} {Pre : Set W}

variable {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} {Rl : Bool → CRuleD16 → Prop} {ε : 𝓔.E []}

/-- Erasure on the RA machine for a derivable judgement, in the partial mode, without
`eq-effect`. -/
theorem Graded.CDerOn.outR_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : Graded.CDerOn Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) :
    RAV.outR R.MR (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m =
        RAV.outR R.MR
          (St.init (r.er.den T (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (r.er.den T (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m :=
  CValidReg9BA.outR_er_ra R hG (Graded.CDerOn.valid_std (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hR hR' h).1 hPre hp hcur hj

/-- (RA-T1′) for the erasure of a closed program with a derivable judgement, in the partial mode,
without `eq-effect`. -/
theorem Graded.CDerOn.run_triple_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : Graded.CDerOn Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (r.er.den T (I.cenv .nil (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostD16 Q (Obs.obs ⊤ ∅)) ∅)) :=
  (Graded.CDerOn.run_triple_ra R hSg h𝓔 hR hR' h hPre).erases hG (CTm9BA.perases_er r PUnit.unit)

/-- (RA-T1′) for the erasure of a closed program with a derivable judgement, in the total mode,
without `eq-effect`. -/
theorem Graded.CDerOn.run_tripleTotal_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : Graded.CDerOn Sg 𝓔 Ax Rl (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (r.er.den T (I.cenv .nil (PUnit.unit : I.env []))))
      (R.upPre Pre) (RAV.plusR (R.upQ (fun _ => exitPostTD16 Q) ∅)) :=
  (Graded.CDerOn.run_tripleTotal_ra R hSg h𝓔 hR hR' h hPre).erases hG (CTm9BA.perases_er r PUnit.unit)

end Closed

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

section Std

variable {𝓔 : Graded.CEffAlg (Std.thrD16 𝔸)} {Ax : CAx9BA (Std.thrD16 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- **Erasure on the RA machine, at the standard model**: a closed program typed from the
specifications of the standard actions, and its erasure, have the same `out_RA` on `overT 𝔸`,
from a memory `p · g` at a view that is current for `p`, with the erasure of `p` a state of the
precondition; and neither faults. -/
theorem Graded.outR_er_std (h𝓔 : 𝓔.ActValid) (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env []))), Views.init V) m =
      outR (overT 𝔸).MR
        (St.init (r.er.den (Std.thrD16 𝔸)
          ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (r.er.den (Std.thrD16 𝔸)
          ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env []))), Views.init V) m :=
  Graded.CDerOn.outR_er_ra (overT 𝔸) overT_rstutters Std.specs_validD16 h𝓔 hR hR' h hPre hp hcur hj

/-- **(RA-T1′) for the erasure, at the standard model, partial mode**: the erasure of a closed
program typed from the specifications of the standard actions has the triple of the program on
the RA machine `overT 𝔸`. -/
theorem Graded.run_triple_er_std (h𝓔 : 𝓔.ActValid) (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTripleV
      (St.init (r.er.den (Std.thrD16 𝔸)
        ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostD16 Q (Obs.obs ⊤ ∅)) ∅)) :=
  Graded.CDerOn.run_triple_er_ra (overT 𝔸) overT_rstutters Std.specs_validD16 h𝓔 hR hR' h hPre

/-- **(RA-T1′) for the erasure, at the standard model, total mode**: moreover no run of the RA
pool on the erasure is infinite and none ends in a deadlock. -/
theorem Graded.run_tripleTotal_er_std (h𝓔 : 𝓔.ActValid) (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsAD16 (Std.thrD16 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (r.er.den (Std.thrD16 𝔸)
        ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostTD16 Q) ∅)) :=
  Graded.CDerOn.run_tripleTotal_er_ra (overT 𝔸) overT_rstutters Std.specs_validD16 h𝓔 hR hR' h hPre

end Std

end RAV

end SSA
