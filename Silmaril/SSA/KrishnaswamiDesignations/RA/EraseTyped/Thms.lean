module

public import Silmaril.SSA.KrishnaswamiValidity.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ErasePool.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.RA.EraseTyped

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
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

/-- **The ghost steps of the RA machine with the ghost step are ghost steps**: at a view, one
that does not fault leaves the memory and the view as they were, makes no name, and has an
outcome.  For any RA machine over the machine of the model. -/
theorem Over.withGhostT_rstutters (R₀ : RAV.Over I.mach Mem) :
    RAV.RStutters (R₀.withGhostT (TyDen I.base)).MR I.IsGhost :=
  Over.proof_withGhostT_rstutters R₀

variable (R : RAV.Over I.Mt Mem) (hG : RAV.RStutters R.MR I.IsGhost)

/-- The pool of the erasure of a term is the pool of the term with its ghost steps erased. -/
theorem CTm.perases_er {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg)
    (γ : I.env Γ) :
    PErases I.IsGhost (St.init (Tree.forget (r.den γ))) (St.init (ETm.den T r.er (I.cenv ξ γ))) :=
  PErases.init ⟨supp γ, Tree.forget_supports (CTm.supports_den r γ)⟩
    ⟨supp (I.cenv ξ γ), ETm.supports_den r.er (I.cenv ξ γ)⟩ (CTm.den_er_reg r γ)

include hG

/-- **Erasure on the RA machine.**  If no run of the RA pool on a term faults from the views `𝒱`
and the memory `m`, the RA pool has the same `out` on the term and on its erasure, from `𝒱` and
`m`; and no run on the erasure faults.  Nothing is asked of the term but that: no typing. -/
theorem CTm.outR_er_of_not_faults {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm T Γ ξ l .reg)
    (γ : I.env Γ) (𝒱 : RAV.Views 𝔸) {m : Mem}
    (hnf : ¬ RAV.RPoolFaults R.MR (St.init (Tree.forget (r.den γ)), 𝒱) m) :
    RAV.outR R.MR (St.init (Tree.forget (r.den γ)), 𝒱) m =
        RAV.outR R.MR (St.init (ETm.den T r.er (I.cenv ξ γ)), 𝒱) m ∧
      ¬ RAV.RPoolFaults R.MR (St.init (ETm.den T r.er (I.cenv ξ γ)), 𝒱) m :=
  RAV.outR_eq_of_perases R.equivariant hG (CTm.perases_er r γ) 𝒱 hnf

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

/-- **Erasure on the RA machine, for a valid closed region.**  From a memory `p · g` at a view
that is current for `p`, with the erasure of `p` a state of `Pre`: the region and its erasure
have the same `out_RA`, and neither faults. -/
theorem _root_.SSA.Designated.SC.CValidReg.outR_er_ra (hr : CValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) :
    RAV.outR R.MR (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m =
        RAV.outR R.MR
          (St.init (ETm.den T r.er (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (ETm.den T r.er (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m :=
  have hnf := (CValidReg.run_triple_ra R hr hPre V p g m ⟨hp, hcur⟩ hj).1
  have h := CTm.outR_er_of_not_faults R hG r PUnit.unit (RAV.Views.init V) hnf
  ⟨h.1, hnf, h.2⟩

/-- **(RA-T1′) for the erasure of a valid closed region, in the partial mode.**  The erasure,
which has no ghost code and no annotation, has the triple of the region on the RA pool: from a
memory `p · g` at a view `V` that is current for `p`, with the erasure of `p` a state of `Pre`, no
run faults, so there is no race, and each exit is an outcome `νB. (x, V', p' · g)` with `V ≤ V'`
and `(x, V', p')` in the lift of the postcondition of the main thread. -/
theorem _root_.SSA.Designated.SC.CValidReg.run_triple_er_ra (hr : CValidReg (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (ETm.den T r.er (I.cenv .nil (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (CValidReg.run_triple_ra R hr hPre).erases hG (CTm.perases_er r PUnit.unit)

/-- **(RA-T1′) for the erasure of a valid closed region, in the total mode.**  Moreover no run of
the RA pool on the erasure is infinite and none ends in a deadlock. -/
theorem _root_.SSA.Designated.SC.CValidRegT.run_tripleTotal_er_ra
    (hr : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (ETm.den T r.er (I.cenv .nil (PUnit.unit : I.env []))))
      (R.upPre Pre) (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  (CValidRegT.run_tripleTotal_ra R hr hPre).erases hG (CTm.perases_er r PUnit.unit)

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T} {Rl : Bool → CRuleD16 → Prop}
    {ε : 𝓔.E []}

/-- Erasure on the RA machine for a derivable judgement, in the partial mode, without
`eq-effect`. -/
theorem CDerOn.outR_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) {V : RA.View 𝔸} {p g m : Mem} (hp : R.erase p ∈ Pre)
    (hcur : R.Cur V p) (hj : Join p g m) :
    RAV.outR R.MR (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m =
        RAV.outR R.MR
          (St.init (ETm.den T r.er (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (Tree.forget (r.den (PUnit.unit : I.env []))), RAV.Views.init V) m ∧
      ¬ RAV.RPoolFaults R.MR
        (St.init (ETm.den T r.er (I.cenv .nil (PUnit.unit : I.env []))), RAV.Views.init V) m :=
  CValidReg.outR_er_ra R hG (CDerOn.valid_std (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg h𝓔 hR hR' h).1 hPre hp hcur hj

/-- (RA-T1′) for the erasure of a closed program with a derivable judgement, in the partial mode,
without `eq-effect`. -/
theorem CDerOn.run_triple_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (ETm.den T r.er (I.cenv .nil (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  (CDerOn.run_triple_ra R hSg h𝓔 hR hR' h hPre).erases hG (CTm.perases_er r PUnit.unit)

/-- (RA-T1′) for the erasure of a closed program with a derivable judgement, in the total mode,
without `eq-effect`. -/
theorem CDerOn.run_tripleTotal_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn Sg 𝓔 Ax Rl (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (ETm.den T r.er (I.cenv .nil (PUnit.unit : I.env []))))
      (R.upPre Pre) (RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  (CDerOn.run_tripleTotal_ra R hSg h𝓔 hR hR' h hPre).erases hG (CTm.perases_er r PUnit.unit)

end Closed

end Ref

/-! ## The standard model -/

namespace RAV

open _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

/-- Ghost steps stutter with the ghost predicate of the interpreted standard model. -/
theorem overT_rstutters : RStutters (overT 𝔸).MR (SC.Std.model 𝔸).IsGhost :=
  Ref.Over.withGhostT_rstutters (I := SC.Std.model 𝔸) (over 𝔸)

section Std

variable {𝓔 : CEffAlg (SC.Std.thr 𝔸)} {Ax : CAx (SC.Std.thr 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- **Erasure on the RA machine, at the standard model**: a closed program typed from the
specifications of the standard actions, and its erasure, have the same `out_RA` on `overT 𝔸`,
from a memory `p · g` at a view that is current for `p`, with the erasure of `p` a state of the
precondition; and neither faults. -/
theorem outR_er_std (h𝓔 : 𝓔.ActValid) (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) {V : RA.View 𝔸} {p g m : Mem 𝔸}
    (hp : (overT 𝔸).erase p ∈ Pre) (hcur : (overT 𝔸).Cur V p) (hj : Join p g m) :
    outR (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env []))), Views.init V) m =
      outR (overT 𝔸).MR
        (St.init (ETm.den (SC.Std.thr 𝔸) r.er
          ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (Tree.forget (r.den (PUnit.unit : (SC.Std.model 𝔸).env []))), Views.init V) m ∧
      ¬ RPoolFaults (overT 𝔸).MR
        (St.init (ETm.den (SC.Std.thr 𝔸) r.er
          ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env []))), Views.init V) m :=
  CDerOn.outR_er_ra (overT 𝔸) overT_rstutters SC.Std.specs_valid h𝓔 hR hR' h hPre hp hcur hj

/-- **(RA-T1′) for the erasure, at the standard model, partial mode**: the erasure of a closed
program typed from the specifications of the standard actions has the triple of the program on
the RA machine `overT 𝔸`. -/
theorem run_triple_er_std (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleV
      (St.init (ETm.den (SC.Std.thr 𝔸) r.er
        ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPost Q (Obs.obs ⊤ ∅)) ∅)) :=
  CDerOn.run_triple_er_ra (overT 𝔸) overT_rstutters SC.Std.specs_valid h𝓔 hR hR' h hPre

/-- **(RA-T1′) for the erasure, at the standard model, total mode**: moreover no run of the RA
pool on the erasure is infinite and none ends in a deadlock. -/
theorem run_tripleTotal_er_std (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssn (SC.Std.thr 𝔸) [A]} {φ : Fx} {P : CAssn (SC.Std.thr 𝔸) []}
    {r : CTm (SC.Std.thr 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn (SC.Std.specs 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsA (SC.Std.thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (SC.Std.thr 𝔸).Fml) ∈
      P.sat (PUnit.unit : (SC.Std.model 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (ETm.den (SC.Std.thr 𝔸) r.er
        ((SC.Std.model 𝔸).cenv .nil (PUnit.unit : (SC.Std.model 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostT Q) ∅)) :=
  CDerOn.run_tripleTotal_er_ra (overT 𝔸) overT_rstutters SC.Std.specs_valid h𝓔 hR hR' h hPre

end Std

end RAV

end SSA.Designated
