module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqUnif.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqTEqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqUnif.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- **Equality at a type has uniformity**: what the rule `fix-unif` asks. -/
theorem _root_.SSA.Designated.SC.EqSem.ofTEq_unif (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : (EqSem.ofTEq T hE hI hW1).Unif :=
  _root_.SSA.Designated.SC.EqSem.proof_ofTEq_unif hE hI hW1

end Ref

end SSA.Designated
