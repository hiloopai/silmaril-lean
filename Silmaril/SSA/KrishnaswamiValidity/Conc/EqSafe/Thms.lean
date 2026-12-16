module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqLawSat.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSafe.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}

/-- The coarsest equality satisfies every law: the two sides of a law are compared only where
both are valid. -/
theorem EqSemD16.ofSafe_satGraded (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (Es : EffSemD16 I)
    (b : Bool) : (EqSemD16.ofSafe T hE hW1).SatGraded Es 𝓔 Ax b :=
  fun _ h h' γ q hq D hD hqD =>
    ⟨(h γ q hq D hD hqD).names hE hW1 hD hqD, (h' γ q hq D hD hqD).names hE hW1 hD hqD⟩

end Ref

end SSA
