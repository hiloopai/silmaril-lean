module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqUnif.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.TEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqUnif.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqTEqUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqUnif.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- **Equality at a type has uniformity**: what the rule `fix-unif` asks. -/
theorem EqSemRev.ofTEq_unif (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) : (EqSemRev.ofTEq T hE hI hW1).Unif :=
  EqSemRev.proof_ofTEq_unif hE hI hW1

end Ref

end SSA
