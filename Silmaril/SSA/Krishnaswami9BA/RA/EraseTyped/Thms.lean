module

public import Silmaril.SSA.Krishnaswami9BA.RA.Erase.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Adequacy.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.ErasePool.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.EraseTyped

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Erasure on the RA machine: a typed program and its erasure

`RA/Erase.lean` is the theorem for pools: the RA pool has the same `out` on a pool and on the pool
with its ghost steps erased, if no run on the first faults.  Here it is said of the triples of
`RA/PoolAdequacy.lean` and of the terms of the calculus, with their erasure (`CTm.er`,
`Conc/Erase.lean`; `CTm.den_er`, `Conc/EraseDen.lean`).

The erasure of a term is not typed and its tree has no formulas, so nothing about it comes from
safety.  It has the triple of the term because its runs are those of the term: the same exits,
with the same memories and the same view of the main thread, and no fault, so no race.

* `Over.PoolTripleV.erases`, `Over.PoolTripleTotalV.erases`: the triple in the RA form, and the
  total one, hold of the pool with its ghost steps erased, if they hold of the pool.
* `Over.withGhostT_rstutters`: the ghost steps of the RA machine with the ghost step, over the
  machine of threads of a model, are ghost steps (`RStutters`).  `overT_rstutters`: at the
  standard model.
* `CTm.perases_er`: the pool of the erasure of a term is the pool of the term with its ghost
  steps erased.
* `CTm.outR_er_of_not_faults`: **erasure on the RA machine**, from "no run of the RA pool on the
  term faults".
* `CValidReg.outR_er_ra`, `CValidReg.run_triple_er_ra`: for a valid closed region, from a memory
  `p · g` at a view that is current for `p`: the term and its erasure have the same `out_RA` and
  neither faults; and the erasure has the triple of (RA-T1′).  `CDerOn.outR_er_ra`,
  `CDerOn.run_triple_er_ra`: for a derivable judgement.
* `CValidRegT.run_tripleTotal_er_ra`, `CDerOn.run_tripleTotal_er_ra`: in the total mode, moreover
  no run on the erasure is infinite and none ends in a deadlock.
* `RAV.outR_er_std`, `RAV.run_triple_er_std`, `RAV.run_tripleTotal_er_std`: at the standard model,
  for the RA machine `overT 𝔸`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {X : Type} [Nominal 𝔸 X] {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {R : Over M Mem}
  {G : S.Kind → Prop}

/-- **The triple in the RA form holds of the pool with its ghost steps erased**, if it holds of
the pool: no run faults, and each exit, with the view of the main thread, is an exit of the
pool. -/
theorem Over.PoolTripleV.erases (hG : RStutters R.MR G) {σ τ : St 𝔸 S X} (h : PErases G σ τ)
    {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}
    (ht : R.PoolTripleV σ PR QR) : R.PoolTripleV τ PR QR :=
  Over.PoolTripleV.proof_erases hG h ht

/-- **The total triple in the RA form holds of the pool with its ghost steps erased**, if it
holds of the pool: a run of the erasure that diverges is one of the pool, and a run of the
erasure that ends in a deadlock gives a run of the pool that ends in a deadlock or diverges. -/
theorem Over.PoolTripleTotalV.erases (hG : RStutters R.MR G) {σ τ : St 𝔸 S X}
    (h : PErases G σ τ) {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}
    (ht : R.PoolTripleTotalV σ PR QR) : R.PoolTripleTotalV τ PR QR :=
  Over.PoolTripleTotalV.proof_erases hG h ht

end RAV

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Mem : Type} [NomSepAlg 𝔸 Mem]

/-- **The ghost steps of the RA machine with the ghost step are ghost steps**: at a view, one
that does not fault leaves the memory and the view as they were, makes no name, and has an
outcome.  For any RA machine over the machine of the model. -/
theorem Over.withGhostT_rstutters (R₀ : RAV.Over I.mach Mem) :
    RAV.RStutters (R₀.withGhostT (TyDen I.base)).MR I.IsGhost :=
  Over.proof_withGhostT_rstutters R₀

variable (R : RAV.Over I.Mt Mem) (hG : RAV.RStutters R.MR I.IsGhost)

/-- The pool of the erasure of a term is the pool of the term with its ghost steps erased. -/
theorem CTm9BA.perases_er {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm9BA T Γ ξ l .reg)
    (γ : I.env Γ) :
    PErases I.IsGhost (St.init (Tree.forget (r.den γ))) (St.init (r.er.den T (I.cenv ξ γ))) :=
  PErases.init ⟨supp γ, Tree.forget_supports (CTm9BA.supports_den r γ)⟩
    ⟨supp (I.cenv ξ γ), ETm.supports_den r.er (I.cenv ξ γ)⟩ (CTm9BA.den_er_reg r γ)

include hG

/-- **Erasure on the RA machine.**  If no run of the RA pool on a term faults from the views `𝒱`
and the memory `m`, the RA pool has the same `out` on the term and on its erasure, from `𝒱` and
`m`; and no run on the erasure faults.  Nothing is asked of the term but that: no typing. -/
theorem CTm9BA.outR_er_of_not_faults {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r : CTm9BA T Γ ξ l .reg)
    (γ : I.env Γ) (𝒱 : RAV.Views 𝔸) {m : Mem}
    (hnf : ¬ RAV.RPoolFaults R.MR (St.init (Tree.forget (r.den γ)), 𝒱) m) :
    RAV.outR R.MR (St.init (Tree.forget (r.den γ)), 𝒱) m =
        RAV.outR R.MR (St.init (r.er.den T (I.cenv ξ γ)), 𝒱) m ∧
      ¬ RAV.RPoolFaults R.MR (St.init (r.er.den T (I.cenv ξ γ)), 𝒱) m :=
  RAV.outR_eq_of_perases R.equivariant hG (CTm9BA.perases_er r γ) 𝒱 hnf

section Closed

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssnD16 T [A]} {φ : Fx} {P : CAssnD16 T []}
  {r : CTm9BA T [] .nil (.arr A) .reg} {Pre : Set W}

/-- **Erasure on the RA machine, for a valid closed region.**  From a memory `p · g` at a view
that is current for `p`, with the erasure of `p` a state of `Pre`: the region and its erasure
have the same `out_RA`, and neither faults. -/
theorem CValidReg9BA.outR_er_ra (hr : CValidReg9BA (.arr A Q φ) r P)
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
  have hnf := (CValidReg9BA.run_triple_ra R hr hPre V p g m ⟨hp, hcur⟩ hj).1
  have h := CTm9BA.outR_er_of_not_faults R hG r PUnit.unit (RAV.Views.init V) hnf
  ⟨h.1, hnf, h.2⟩

/-- **(RA-T1′) for the erasure of a valid closed region, in the partial mode.**  The erasure,
which has no ghost code and no annotation, has the triple of the region on the RA pool: from a
memory `p · g` at a view `V` that is current for `p`, with the erasure of `p` a state of `Pre`, no
run faults, so there is no race, and each exit is an outcome `νB. (x, V', p' · g)` with `V ≤ V'`
and `(x, V', p')` in the lift of the postcondition of the main thread. -/
theorem CValidReg9BA.run_triple_er_ra (hr : CValidReg9BA (.arr A Q φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (r.er.den T (I.cenv .nil (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostD16 Q (Obs.obs ⊤ ∅)) ∅)) :=
  (CValidReg9BA.run_triple_ra R hr hPre).erases hG (CTm9BA.perases_er r PUnit.unit)

/-- **(RA-T1′) for the erasure of a valid closed region, in the total mode.**  Moreover no run of
the RA pool on the erasure is infinite and none ends in a deadlock. -/
theorem CValidRegT9BA.run_tripleTotal_er_ra
    (hr : CValidRegT9BA (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (r.er.den T (I.cenv .nil (PUnit.unit : I.env []))))
      (R.upPre Pre) (RAV.plusR (R.upQ (fun _ => exitPostTD16 Q) ∅)) :=
  (CValidRegT9BA.run_tripleTotal_ra R hr hPre).erases hG (CTm9BA.perases_er r PUnit.unit)

variable {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T} {Rl : Bool → CRuleD16 → Prop} {ε : 𝓔.E []}

/-- Erasure on the RA machine for a derivable judgement, in the partial mode, without
`eq-effect`. -/
theorem CDerOn9BA.outR_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn9BA Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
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
  CValidReg9BA.outR_er_ra R hG (CDerOn9BA.valid_std (mach_equivariant_of_over R)
    (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R) hSg hR hR' h).1 hPre hp hcur hj

/-- (RA-T1′) for the erasure of a closed program with a derivable judgement, in the partial mode,
without `eq-effect`. -/
theorem CDerOn9BA.run_triple_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn9BA Sg 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleV (St.init (r.er.den T (I.cenv .nil (PUnit.unit : I.env [])))) (R.upPre Pre)
      (RAV.plusR (R.upQ (fun _ => exitPostD16 Q (Obs.obs ⊤ ∅)) ∅)) :=
  (CDerOn9BA.run_triple_ra R hSg hR hR' h hPre).erases hG (CTm9BA.perases_er r PUnit.unit)

/-- (RA-T1′) for the erasure of a closed program with a derivable judgement, in the total mode,
without `eq-effect`. -/
theorem CDerOn9BA.run_tripleTotal_er_ra
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    (h : CDerOn9BA Sg 𝓔 Ax Rl (.reg .tot (.arr A ((obsAD16 T [A] ⊤ ∅).star Q) φ) r P ε))
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (r.er.den T (I.cenv .nil (PUnit.unit : I.env []))))
      (R.upPre Pre) (RAV.plusR (R.upQ (fun _ => exitPostTD16 Q) ∅)) :=
  (CDerOn9BA.run_tripleTotal_ra R hSg hR hR' h hPre).erases hG (CTm9BA.perases_er r PUnit.unit)

end Closed

end Ref

/-! ## The standard model -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Ref

/-- The ghost steps of the RA machine `overT 𝔸` are ghost steps. -/
theorem overT_rstutters : RStutters (overT 𝔸).MR (Std.modelD16 𝔸).IsGhost :=
  Ref.Over.withGhostT_rstutters (I := Std.modelD16 𝔸) (over 𝔸)

section Std

variable {𝓔 : CEffAlg9BA (Std.thrD16 𝔸)} {Ax : CAx9BA (Std.thrD16 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- **Erasure on the RA machine, at the standard model**: a closed program typed from the
specifications of the standard actions, and its erasure, have the same `out_RA` on `overT 𝔸`,
from a memory `p · g` at a view that is current for `p`, with the erasure of `p` a state of the
precondition; and neither faults. -/
theorem outR_er_std (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn9BA (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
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
  CDerOn9BA.outR_er_ra (overT 𝔸) overT_rstutters Std.specs_validD16 hR hR' h hPre hp hcur hj

/-- **(RA-T1′) for the erasure, at the standard model, partial mode**: the erasure of a closed
program typed from the specifications of the standard actions has the triple of the program on
the RA machine `overT 𝔸`. -/
theorem run_triple_er_std (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn9BA (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTripleV
      (St.init (r.er.den (Std.thrD16 𝔸)
        ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostD16 Q (Obs.obs ⊤ ∅)) ∅)) :=
  CDerOn9BA.run_triple_er_ra (overT 𝔸) overT_rstutters Std.specs_validD16 hR hR' h hPre

/-- **(RA-T1′) for the erasure, at the standard model, total mode**: moreover no run of the RA
pool on the erasure is infinite and none ends in a deadlock. -/
theorem run_tripleTotal_er_std (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : CDerOn9BA (Std.specsD16 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsAD16 (Std.thrD16 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    (overT 𝔸).PoolTripleTotalV
      (St.init (r.er.den (Std.thrD16 𝔸)
        ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env []))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostTD16 Q) ∅)) :=
  CDerOn9BA.run_tripleTotal_er_ra (overT 𝔸) overT_rstutters Std.specs_validD16 hR hR' h hPre

end Std

end RAV

end SSA
