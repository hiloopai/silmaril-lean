module

public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Thms
public import Silmaril.Logic.Lem.Indreln.ToHOL.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition
public import Silmaril.Logic.Lem.ToIsabelle.Thms

/-! # Full HOL quantification and both induced target interpretations -/

public section
namespace Silmaril.Logic.Lem.Indreln.Positive.Compile

open Core
open HOL4.FromLem
variable {T : TypeModel} {n m : Nat} {F : Fragment} {σ : Signature n m}
  (M : Model F) (δ : TyEnv n) (rs : List (Clause F σ))
  (h : Monotone (consequences M δ rs)) (i : Fin m)

/-- In sorted HOL the generated quantifiers expand to equality with
the constantly true function. The unused primitive table is arbitrary. -/
theorem hol_eval_iff (Q : Model ⟨Indreln.Compile.Quantifier⟩)
    (free : @HOL.FreeEnv _ (Core.ToHOL.families (Indreln.Compile.language F) δ))
    (y : @HOL.DenoteTy _ (Core.ToHOL.families (Indreln.Compile.language F) δ)
      (Core.ToHOL.ty _ (predicateTypes σ i))) :
    @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (Indreln.ToHOL.model M Q) δ)
      _ _ free (Core.ToHOL.env (Γ := Fin.elim0) _ δ (fun j => j.elim0))
      (Indreln.ToHOL.checked (declaration rs i)).tm (Core.ToHOL.ty _ (predicateTypes σ i)) y ↔
      y = Core.ToHOL.encode _ δ (predicateTypes σ i) (characteristic (denotes M δ rs h) i) := by
  rw [← value_eq M δ rs h i]
  exact Indreln.ToHOL.eval_iff M Q δ free (declaration rs i) _ y

theorem hol4_value (v : Family.Vocabulary n) (stem : String) :
    Family.read v (declaration rs i) stem (Indreln.Compile.model M) δ =
      characteristic (denotes M δ rs h) i :=
  (Family.read_eq _ _ _ _ _).trans (value_eq M δ rs h i)

/-- Any HOL4 expansion with this parent and defining equation suffices. -/
theorem hol4_equation (v : Family.Vocabulary n) (stem : String) :
    let d := Family.define v (declaration rs i) stem
    ∀ X : HOL4.Model d.target, X.reduct d.inclusion = Family.parent v (declaration rs i) (Indreln.Compile.model M) δ →
      (d.equation Fin.elim0).closed X = true →
      HEq ((d.ref Fin.elim0).closed X) (characteristic (denotes M δ rs h) i) :=
  fun X red eq => (Family.defined_value v _ _ _ δ X red eq).trans (heq_of_eq (value_eq M δ rs h i))

theorem isabelle_value :
    ToIsabelle.value (ToIsabelle.encodeTable (Indreln.Compile.model M)) (declaration rs i) δ =
      ToIsabelle.nativeEquiv T δ _ (characteristic (denotes M δ rs h) i) := by
  rw [ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, value_eq M δ rs h]

end Silmaril.Logic.Lem.Indreln.Positive.Compile
