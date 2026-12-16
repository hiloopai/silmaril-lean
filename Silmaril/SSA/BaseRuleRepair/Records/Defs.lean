module

public import Silmaril.SSA.BaseRuleRepair.Arrow.Thms

/-!
# Meet and existential equations at record entries

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.11 and proof §1.9.
The induction on the record and witness exchange adapt `RuleCorrespondence.Records`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BaseRuleRepair

open Ref Nom BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A : S.Ty} {B : LTyR I (A :: Γ) k}

/-- The argument sorts at the leaves of a record. No binder is needed for the empty record. -/
def arguments : S.LTy → List S.Ty
  | .arr A => [A]
  | .prod p q => arguments p ++ arguments q
  | .top => []

/-- A base equation with the two §4.1 partial typings. The typings
carry no effect promises. The equation is independent of entry grades. -/
structure TypedEquation (Sg : Specs I) (E : EffAlg I) (L : LTyR I Γ l)
    (t u : RTm I Γ l (.lab k)) (M : LTyR I Γ k) : Prop where
  left : Der Sg E (.lab .part L t (M.set .none))
  right : Der Sg E (.lab .part L u (M.set .none))
  equation : Der Sg E (.eqLab L t u M)

end SSA.BaseRuleRepair
