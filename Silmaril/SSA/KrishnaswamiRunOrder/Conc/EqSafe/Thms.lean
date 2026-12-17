module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqLawSat.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSafe.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T} {Ax : CAx T}

/-- The coarsest equality satisfies every law: the two sides of a law are compared only where
both are valid. -/
theorem _root_.SSA.RunOrder.SC.EqSem.ofSafe_sat (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (Es : EffSem I)
    (b : Bool) : (EqSem.ofSafe T hE hW1).SatRun Es 𝓔 Ax b :=
  fun _ h h' γ q hq D hD hqD =>
    ⟨(h γ q hq D hD hqD).names hE hW1 hD hqD, (h' γ q hq D hD hqD).names hE hW1 hD hqD⟩

end Ref

end SSA.RunOrder
