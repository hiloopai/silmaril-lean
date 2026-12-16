module

public import Silmaril.SSA.SSAParameters.Ordinary.Defs
import Silmaril.SSA.SSAParameters.Strengthen.Thms

public section

namespace SSA.Parameters.Proofs

variable {S : Sig} {Γ L : Ctx S}

theorem trim_eqv (r : Rgn S Γ L) : Rgn.Eqv (trim r) r := by
  induction r with
  | br => exact .refl _
  | let_ a _ ih => exact .let_congr a ih
  | letpair a _ ih => exact .letpair_congr a ih
  | case a _ _ ih it => exact .case_congr a ih it
  | wh _ _ _ ih iw => exact (eliminate_eqv _ _).trans (.wh_congr ih iw)

end SSA.Parameters.Proofs
