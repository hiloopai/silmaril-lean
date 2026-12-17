module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiTotalRuns.Thread.PoolAdequacyTot.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Conc/ClosedBelow.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem _root_.SSA.SC.CValidRegT.proof_run_tripleTotal_below [Nonempty T.Fml]
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r r' : CTm T [] .nil (.arr A) .reg}
    (hle : ∀ q ∈ P.sat (PUnit.unit : I.env []), ∀ D : Finset 𝔸, supp q.1 ⊆ D →
      Pool.LeRet I.Mt T.sem D (r.den (PUnit.unit : I.env [])) (r'.den (PUnit.unit : I.env []))
        q.1)
    (hr' : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r' P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  Pool.LeRet.tripleTotal_closed_runs (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    (Model.mt_not_blocked hnb)
    (fun h hh => ⟨supp h, subset_rfl, hle _ (hPre h hh) (supp h) (by
      show supp ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h
      rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty])⟩)
    (CValidRegT.run_tripleTotal hE hW1 hr' hPre)

end Ref

end SSA.Designated
