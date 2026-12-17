module

public import Silmaril.SSA.StandardClosedRuns.Institution.Defs

/-! Exact interpretation of Krishnaswami's two equation judgments as native contracts. -/

public section

namespace SSA.StandardClosedRuns.Institution

open Nom Designated Designated.Ref Designated.SC Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] {S : Sig}
  {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {E : EqSemRuns T} {L : LTyR T.parts Γ l}

/-- Institutional validity at the identity link is exactly the semantic region equation. -/
theorem region_iff {r u : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    Native.Valid (regions E) (Native.contract P.sat (r, u) L.at) ↔ CEqRegRuns E L r u P :=
  Native.contract_iff _ _ _ _

/-- The input model of the label contract ranges over every environment and incoming value. -/
theorem label_iff {t u : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k} :
    Native.Valid (labels E)
      (Native.contract (fun g => K.at g.1 g.2) (t, u) (fun g => L.at g.1)) ↔ CEqLabRuns E L t u K :=
  (Native.contract_iff _ _ _ _).trans ⟨fun h γ e => h (γ, e), fun h g => h g.1 g.2⟩

end SSA.StandardClosedRuns.Institution
