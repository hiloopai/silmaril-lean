module

public import Silmaril.SSA.BaseRecordEquality.Meet.Thms
public import Silmaril.SSA.BaseRuleRepair.Support.Thms

/-!
# Recovering a label argument by functional observation

New derivations for Neel Krishnaswami's *ssa-v2*, base §§4.1 and 4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BaseRecordEquality

open Ref Nom SepAlg BaseStructure BaseRuleRepair

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A B : S.Ty} {T : LTyR I (B :: Γ) k}

/-- At a fixed environment, any two entry footprints inside a common
whole give the same argument. Different record leaves are independent. -/
def Recoverable : {k : S.LTy} → LTyR I Γ k → Prop
  | _, .arr _ P _ => ∀ γ, (P.fam γ).Functional
  | _, .prod P Q => Recoverable P ∧ Recoverable Q
  | _, .top => True

end SSA.BaseRecordEquality
