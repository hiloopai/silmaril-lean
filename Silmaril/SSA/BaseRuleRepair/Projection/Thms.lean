module

public import Silmaril.SSA.BaseStructure.Thms
import Silmaril.Proofs.SSA.BaseRuleRepair.Projection

/-!
# Extending a stoup by an unused left component

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.6, 4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Ref Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j : S.LTy}
  {L : LTyR I Γ l} {J : LTyR I Γ j}

/-- Add an unused stoup component in either mode. Preserve all effects, even through
read-only invariance and replacement. No effect-algebra laws are required. -/
theorem project_lab {m : Mode} {t : RTm I Γ l (.lab j)} (K : LTyR I Γ k)
    (d : Der Sg E (.lab m L t J)) :
    Der Sg E (.lab m (.prod K L) (t.ssubst (.snd .stoup)) J) :=
  Proofs.project_lab K d

/-- Region form of the same change of stoup. -/
theorem project_reg {m : Mode} {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : E.E Γ}
    (K : LTyR I Γ k) (d : Der Sg E (.reg m L r P ε)) :
    Der Sg E (.reg m (.prod K L) (r.ssubst (.snd .stoup)) P ε) :=
  Proofs.project_reg K d

end SSA.BaseRuleRepair
