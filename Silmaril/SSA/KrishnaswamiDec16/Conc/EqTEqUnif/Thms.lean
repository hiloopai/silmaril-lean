module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqUnif.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqTEqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqUnif.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Equality at a type has uniformity (notes/concurrent/equations.md 4.6; theorems.md (T2))

`Machine.TEq.unif` of `Thread/TEqUnif.lean` is the rule of uniformity for equality at a type.
Here it is what the rule `fix-unif` asks of the instance `EqSem.ofTEq` (`EqSem.Unif`,
`Conc/EqUnif.lean`), so the rule is sound of equality at a type with no hypothesis.

* `EqSem.ofTEq_unif`: `(EqSem.ofTEq T hE hI hW1).Unif`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- **Equality at a type has uniformity**: what the rule `fix-unif` asks. -/
theorem EqSemD16.ofTEq_unif (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : (EqSemD16.ofTEq T hE hI hW1).Unif :=
  EqSemD16.proof_ofTEq_unif hE hI hW1

end Ref

end SSA
