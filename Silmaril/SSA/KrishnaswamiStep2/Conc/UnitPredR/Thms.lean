module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.UnitPredR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqLawSat.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/UnitPredR.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- **(d), for a law, on runs.**  Each instance of a law that the equality of pools on runs
satisfies, with two valid sides, keeps the predicates of the unit. -/
theorem CLaw.unit_iff {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool}
    (hSat : SC.EqSem.Sat (Designated.SC.EqSem.poolR T hE hI hW1 hL) Es 𝓔 Ax b)
    (hl : CLaw 𝓔 Ax (fun j => j.ValidSeg Es) b L r r' P) (hv : CValidReg L r P)
    (hv' : CValidReg L r' P) (π : Pred) : CUnitReg π r P ↔ CUnitReg π r' P :=
  Designated.SC.CEqReg.unit_iffR hE hI hW1 hL (hSat hl hv hv') π

end Ref

end SSA.Vff77e904
