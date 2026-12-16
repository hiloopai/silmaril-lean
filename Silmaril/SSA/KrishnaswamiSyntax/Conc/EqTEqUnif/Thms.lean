module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqUnif.Thms
import Silmaril.Proofs.SSA.KrishnaswamiSyntax.Conc.EqTEqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqUnif.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- **Equality at a type has uniformity**: what the rule `fix-unif` asks. -/
theorem _root_.SSA.Interpreted.SC.EqSem.ofTEq_unif (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : (EqSem.ofTEq T hE hI hW1).Unif :=
  _root_.SSA.Interpreted.SC.EqSem.proof_ofTEq_unif hE hI hW1

end Ref

end SSA.Interpreted
