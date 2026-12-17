module

public import Silmaril.SSA.KrishnaswamiHereditaryLaws.Conc.TotClLaws.Thms
public import Silmaril.SSA.KrishnaswamiTotalRoutine.Conc.TotBelowLaws.Thms
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClEnd.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryEnd.Conc.TotClEnd

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/TotClEnd.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- **The end theorem for (T⇓).**  A closed program valid for (T⇓) with the stoup
`(x : A) ⇒ obs(⊤, ∅) ∗ Q` has the total triple at the scheduler from the states of `P`. -/
theorem _root_.SSA.Ref.scTotCl_run_tripleTotal (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
    {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []} {r : CTm T [] .nil (.arr A) .reg}
    (hv : (scTotCl T).ValidReg (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P) {Pre : Set W}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈
      P.sat (PUnit.unit : I.env [])) :
    I.Mt.withSched.TripleTotal
      (SSA.run (St.init (Tree.forget (r.den (PUnit.unit : I.env [])))))
      Pre (Machine.plus (exitPostT Q)) :=
  _root_.SSA.Ref.proof_scTotCl_run_tripleTotal hE hI hW1 hL hnb hv hPre

end Designated.Ref

end SSA
