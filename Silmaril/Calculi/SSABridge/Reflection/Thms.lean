module

public import Silmaril.Calculi.SSABridge.Reflection.Operations
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Intrinsic.Model.Thms
import Silmaril.Proofs.Calculi.SSABridge.Reflection.Substitution

/-!
# Neel Krishnaswami's λ_iter and native LetIter

New Silmaril comparison of the full positional abort-extended equations
with the original equations, the two term models and categorical validity.
See the topic guide and `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.Calculi.SSABridge

open Isotope.LetIter.LocallyNameless Isotope.LetIter.Semantics.Categorical.Syntactic

variable {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A : S.Ty}

/-- The reindexing law `Reflection.eval_subst` covers *all* native
simultaneous pure typed substitutions between these contexts. -/
theorem substitution_image (θ : Fin Γ.length → Tm Empty (Op S) Δ.length) :
    (∃ σ : SSA.Subst Γ Δ, substitution σ = θ) ↔
      PureTypedSubst false .nil (context Γ) (context Δ) θ :=
  Proofs.Reflection.substitution_image θ

/-- Equality in the native syntactic Freyd model and in the indexed term
model have the same kernel. The native typings may be chosen independently. -/
theorem Reflection.termModels_agree {a b : Tm Empty (Op S) Γ.length}
    (da : Derivation (Op S) .nil (context Γ) a (typeCode A))
    (db : Derivation (Op S) .nil (context Γ) b (typeCode A)) :
    repairedDenoteInSyntax false da = repairedDenoteInSyntax false db ↔
      Reflection.eval (SSA.Syn.interp S) da.toHasType = Reflection.eval (SSA.Syn.interp S) db.toHasType :=
  (repairedDenoteInSyntax_eq_iff false da db).trans (Reflection.eval_termModel_eq_iff _ _).symm

/-- Universal validity in the native coherent, locally small class is
exactly derivability in the original intrinsic computation theory. -/
theorem toIter_valid_iff {a b : SSA.Tm S .imp Γ A}
    (da : Derivation (Op S) .nil (context Γ) (toIter a) (typeCode A))
    (db : Derivation (Op S) .nil (context Γ) (toIter b) (typeCode A)) :
    RepairedLocallySmallValidity false da db ↔ SSA.Eqv a b :=
  (abortEquiv_iff_repairedLocallySmallValidity false da db).symm.trans toIter_eqv_iff

end Silmaril.Calculi.SSABridge
