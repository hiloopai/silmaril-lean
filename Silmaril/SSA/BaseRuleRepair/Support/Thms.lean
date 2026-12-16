module

public import Silmaril.SSA.BaseRuleRepair.Records.Thms
import Silmaril.Proofs.SSA.BaseRuleRepair.Support

/-!
# Replacement and records with name-free arguments

New proofs for Neel Krishnaswami's *ssa-v2*, base §§4.1, 4.11 and proof §1.9.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair

open Ref Nom BaseStructure

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k j : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}
  {A : S.Ty} {B : LTyR I (A :: Γ) k}

/-- Allow every base rule including arbitrary nested replacement when
the entry arguments carry no names. The environment can carry names. -/
theorem meet_supported (g : EffectSubst E) (free : ∀ C ∈ arguments k, ∀ a : I.ty C, supp (𝔸 := 𝔸) a = ∅)
    (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N) :
    TypedEquation Sg E L t u (M.meet N) :=
  Proofs.meet_supported g free d e

/-- Existential equality with unrestricted derivations and name-free
entry arguments. There is no support restriction on the witness. -/
theorem ex_supported (g : EffectSubst E) (free : ∀ C ∈ arguments k, ∀ a : I.ty C, supp (𝔸 := 𝔸) a = ∅)
    (d : TypedEquation Sg E L.wk t.wk u.wk B) :
    TypedEquation Sg E L t u B.ex :=
  Proofs.ex_supported g free d

end SSA.BaseRuleRepair
