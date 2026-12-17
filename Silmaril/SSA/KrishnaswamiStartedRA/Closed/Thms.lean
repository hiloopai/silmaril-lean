module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClEnd.Thms
public import Silmaril.SSA.KrishnaswamiStartedRA.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiStartedRA.SafetyRunsTotCl.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStartedRA.Exit

/-!
# Closed regions returning the full observation

[**Neel Krishnaswami**](../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/RA/AdequacyRuns.lean` at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`.
See the [guarded RA guide](../../../../docs/ssa/ssa-v2/krishnaswami-started-ra.md).
-/

public section

namespace SSA.V933cfb5a.Ref

open Designated Designated.Ref Designated.SC Nom SepAlg
open V5f8fd950.Ref (scTotCl scTotCl_run_tripleTotal)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : SSA.RAV.Over I.Mt Mem)
  {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] .nil (.arr A) .reg} {Pre : Set W}

omit [NomSepAlg 𝔸 Mem] in
/-- At each admitted heap, run validity gives the exit assertion with no observation. -/
theorem scTotCl_validRuns_exit
    (hv : (scTotCl T).ValidReg (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P) {h : W}
    (hh : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env [])) :
    SSA.Pool.ValidRuns I.Mt T.sem (fun _ => exitPostT Q) (fun _ => ∅) (supp h)
      (r.den (PUnit.unit : I.env [])) ((h, emp) : Part 𝔸 W T.Fml) :=
  Proofs.scTotCl_validRuns_exit hv hh

/-- SC guarded total validity and nonblocking base actions give native RA totality. -/
theorem scTotCl_run_tripleTotal_ra
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hv : (scTotCl T).ValidReg (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (SSA.RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  V933cfb5a.RAV.validRuns_poolTripleTotalV (sem := T.sem)
    (fun h hh => ⟨supp h, subset_rfl, scTotCl_validRuns_exit hv (hPre h hh)⟩)
    (scTotCl_run_tripleTotal (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
      (mach_localAct_of_over R) hnb hv hPre)

/-- Apply the same theorem from validity on RA holdings through erasure. -/
theorem raTotCl_run_tripleTotal_ra
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    (hv : (raTotCl R T).ValidReg (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P)
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    R.PoolTripleTotalV (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))) (R.upPre Pre)
      (SSA.RAV.plusR (R.upQ (fun _ => exitPostT Q) ∅)) :=
  scTotCl_run_tripleTotal_ra R hnb ((raTotCl_validReg_sc R).1 hv) hPre

end SSA.V933cfb5a.Ref
