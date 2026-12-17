module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqSafeRuns.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqLawSatRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSafeRuns.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- The coarsest equality on runs satisfies every law: the two sides of a law are compared only
where both are valid on runs. -/
theorem _root_.SSA.Vff77e904.SC.EqSemRuns.ofValid_sat (Es : EffSem I) (b : Bool) :
    SC.EqSemRuns.Sat (EqSemRuns.ofValid T hE hI hW1 hL) Es 𝓔 Ax b :=
  fun _ h h' γ q hq D hD hqD =>
    ⟨SSA.Pool.ValidRuns.names hW1 (h γ q hq D hD hqD), SSA.Pool.ValidRuns.names hW1 (h' γ q hq D hD hqD)⟩

end Ref

end SSA.Vff77e904
