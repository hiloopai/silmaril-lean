module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiTotalRuns.Thread.PoolAdequacyTot.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
import Silmaril.Proofs.SSA.KrishnaswamiTotalRuns.Conc.ClosedBelow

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

/-- Transfer the end theorem down return refinement on the admitted parts of a closed region. -/
theorem _root_.SSA.SC.CValidRegT.run_tripleTotal_below [Nonempty T.Fml]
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
  SSA.SC.CValidRegT.proof_run_tripleTotal_below hE hI hW1 hnb hle hr' hPre

/-- The forward comparison in pool equality suffices for the lower region's total triple. -/
theorem _root_.SSA.SC.PoolEqAtRuns.run_tripleTotal [Nonempty T.Fml]
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {r r' : CTm T [] .nil (.arr A) .reg} (heq : PoolEqAtRuns r r' P)
    (hr' : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r' P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  SSA.SC.CValidRegT.run_tripleTotal_below hE hI hW1 hnb
    (fun q hq D hD => (heq PUnit.unit q hq D
      ((supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)) hD).1) hr' hPre

/-- A closed equation can use any hole type. Only the upper region needs total validity. -/
theorem _root_.SSA.SC.CEqRegRuns.run_tripleTotal [Nonempty T.Fml]
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) {A : S.Ty} {Q : CAssn T [A]} {φ : Fx}
    {P : CAssn T []} {L : LTyR T.parts [] (.arr A)} {r r' : CTm T [] .nil (.arr A) .reg}
    (heq : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P)
    (hr' : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r' P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  SSA.SC.PoolEqAtRuns.run_tripleTotal hE hI hW1 hnb
    ((ceqRegRuns_pool_iff hE hI hW1 hL).1 heq).2.2 hr' hPre

end Ref

end SSA.Designated
