module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClLaws.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClEnd.Thms
public import Silmaril.SSA.KrishnaswamiTotalRoutine.Conc.TotBelowLaws.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedTotal.Conc.TotClEnd

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotClEnd.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

namespace SSA.V5f8fd950.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- **The end theorem for (T⇓).**  A closed program valid for (T⇓) with the stoup
`(x : A) ⇒ obs(⊤, ∅) ∗ Q` has the total triple at the scheduler from the states of `P`. -/
theorem scTotCl_run_tripleTotal (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg}
    (hv : (scTotCl T).ValidReg (.arr A ((Designated.Ref.obsA T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  proof_scTotCl_run_tripleTotal hE hI hW1 hL hnb hv hPre

end SSA.V5f8fd950.Ref
