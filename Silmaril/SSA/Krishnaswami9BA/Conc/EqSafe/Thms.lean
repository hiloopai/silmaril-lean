module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSafe.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqSafe.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}

/-- The coarsest equality satisfies every law: the two sides of a law are compared only where
both are valid. -/
theorem EqSemD16.ofSafe_sat9BA (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (Es : EffSemD16 I)
    (b : Bool) : (EqSemD16.ofSafe T hE hW1).Sat9BA Es 𝓔 Ax b :=
  fun _ h h' γ q hq D hD hqD =>
    ⟨(h γ q hq D hD hqD).names hE hW1 hD hqD, (h' γ q hq D hD hqD).names hE hW1 hD hqD⟩

end Ref

end SSA
