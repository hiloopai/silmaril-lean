module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Elimination
public import Silmaril.Logic.Lem.Numeric.Vector.Church.Independent

/-! # Whole vector terms in independently interpreted prover models -/

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church
open Core (Term TypeModel TyEnv Val)
variable {n : Nat} {a : Core.Ty n} {T U : TypeModel} (t : Term fragment Fin.elim0 a)

/-- With only bit and vector globals the compiled term has no imported
constants. Independent HOL4 models need only the carrier correspondence. -/
theorem whole_hol4 {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
    (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ U B N.families) (σ : Fin n → HOL4.Ty O 0)
    (h : (relation T U (HOL4.FromLem.params N.families σ) a).readable) :
    let δ := HOL4.FromLem.params N.families σ
    ((relation T U δ a).back h).read (hol4At N std σ (vectors.closed t)) =
      @Term.value _ (types T) _ _ (model T) t δ := by
  intro δ
  rw [hol4At_eq]
  exact Inline.Sound.read_value (vectors_sound T U) δ t h

/-- The checked Isabelle term uses just the ground atom conversions
of the supplied HOL reduct. -/
theorem whole_isabelle.{u} (δ : TyEnv n) (h : (relation T U δ a).readable)
    (N : HOLLight.Model.{u} (ToIsabelle.frame (vectors.closed t)).sig.sig)
    (A : Lem.ToHOL.AtomEquiv U (ToIsabelle.frame (vectors.closed t)).layout δ N)
    (ρ : HOLLight.TypeValuation.{u}) (η : HOLLight.FreeEnv N ρ) :
    ((relation T U δ a).back h).read (isabelleAt (vectors.closed t) δ N A ρ η) =
      @Term.value _ (types T) _ _ (model T) t δ := by
  rw [isabelleAt_eq]
  exact Inline.Sound.read_value (vectors_sound T U) δ t h

end Silmaril.Logic.Lem.Numeric.Vector.Church
