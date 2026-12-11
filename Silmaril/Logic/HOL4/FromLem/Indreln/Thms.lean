module

public import Silmaril.Logic.HOL4.FromLem.Indreln.Defs
public import Silmaril.Logic.Lem.Indreln.Ground.Thms

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Positive

open Lem Family Lem.Indreln

variable {F : Core.Fragment} {n m : Nat} {T : Core.TypeModel}
variable {σ : Lem.Indreln.Signature n m} (V : Vocabulary n) (B : Block F σ)
  (M : Core.Model F) (δ : Core.TyEnv n) (i : Fin m)

/-- The defining equation and the specified parent reduct force the
least predicate. The canonical expansion supplies both premises. -/
theorem equation_value :
    let d := declaration V B i
    ∀ X : Model d.target, X.reduct d.inclusion = parent V (Compile.declaration B i) (Compile.model M) δ →
      (d.equation Fin.elim0).closed X = true →
      HEq ((d.ref Fin.elim0).closed X) (characteristic (B.denotes M δ) i) :=
  fun X h e => (defined_value V _ _ (Compile.model M) δ X h e).trans
    (heq_of_eq (Compile.value_eq M δ B i))

/-- Subsequent blocks see this very value through Lem's extension. -/
theorem previous :
    Compile.extend B M _ (Sum.inr (Lem.Indreln.Symbol.rel i)) δ = predicates V B M δ i :=
  (read_eq V (Compile.declaration B i) (B.names i) (Compile.model M) δ).symm

theorem exact_relations : relations (predicates V B M δ) = B.denotes M δ := by
  have e : predicates V B M δ = characteristic (B.denotes M δ) :=
    funext fun j => (read_eq V _ _ _ δ).trans (Compile.value_eq M δ B j)
  rw [e, relations_characteristic]

theorem least : IsLeast {X | B.Closed M δ X} (relations (predicates V B M δ)) := by
  rw [exact_relations]; exact B.isLeast M δ

theorem unfolds :
    consequences M δ B.ruleSet (relations (predicates V B M δ)) = relations (predicates V B M δ) := by
  rw [exact_relations]; exact B.unfold M δ

theorem derives_iff (j : Fact T σ δ) :
    Silmaril.Semantics.SOS.Derives (B.ground M δ) j ↔ j.holds (relations (predicates V B M δ)) := by
  rw [exact_relations]; exact B.derives_iff M δ j

end Silmaril.Logic.HOL4.FromLem.Positive
