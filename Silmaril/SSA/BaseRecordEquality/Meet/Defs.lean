module

public import Silmaril.SSA.BaseRuleRepair.Records.Thms
public import Silmaril.SSA.BaseRuleRepair.Branch.Thms

/-!
# Label equality over an observable cover

New derivations for Neel Krishnaswami's *ssa-v2*, base §§4.1 and 4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BaseRecordEquality

open Ref Nom SepAlg BaseRuleRepair

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A : S.Ty}

/-- Assign each footprint on the union to a side which admits it.
At a fixed environment two differently assigned footprints must never
occur inside the same state. Assertions already require equivariance. -/
def ObservableCover (P Q : Assn I Γ) : Prop :=
  ∃ X Y : Assn I Γ, X.Entails P ∧ Y.Entails Q ∧ (P.or Q).Entails (X.or Y) ∧
    ∀ γ x y a b w, x ∈ X.sat γ → y ∈ Y.sat γ → Join a x w → Join b y w → False

/-- Choose the cover separately at each entry, with the argument in scope. -/
def Covered : {k : S.LTy} → LTyR I Γ k → LTyR I Γ k → Prop
  | _, .arr _ P _, .arr _ Q _ => ObservableCover P Q
  | _, .prod P Q, .prod R T => Covered P R ∧ Covered Q T
  | _, .top, .top => True

end SSA.BaseRecordEquality
