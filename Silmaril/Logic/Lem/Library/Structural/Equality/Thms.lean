module

public import Silmaril.Logic.Lem.Library.Structural.Equality.Defs
import Silmaril.Proofs.Logic.Lem.Library.Structural.Equality.Maybe
import Silmaril.Proofs.Logic.Lem.Library.Structural.Equality.Either

/-! # When Lem's dictionary comparisons denote the targets' structural equality -/

public section
namespace Silmaril.Logic.Lem.Library.Structural
open Core Structural.Source

variable {D : TypeModel} {F : Fragment} {M : @Model D F}
  (L : Sugar.Library M) (Q : Sugar.Full M)

private theorem logical_iff (A : HOL.Pointed) (eq : A.carrier → A.carrier → Bool) :
    eq = @Term.value _ D _ _ M (Basic.structural L Q) (fun _ => A) ↔ Lists.Equality.Structural eq := by
  have law := Basic.structural_law L Q (fun _ => A)
  refine ⟨fun e => e.symm ▸ law, fun h => funext fun x => funext fun y => ?_⟩
  exact Bool.eq_iff_iff.mpr ((h x y).trans (law x y).symm)

namespace Maybe.Source
variable (h : (group old).Realizes D)
variable (δ : TyEnv 1) (eq : (δ 0).carrier → (δ 0).carrier → Bool)

theorem equal_rep (x y : Option (δ 0).carrier) :
    (equalRef h).apply δ eq (rep h (k := 0) δ x) (rep h (k := 0) δ y) = optionBy eq x y :=
  Proofs.equal_rep ..

theorem structural_iff :
    Lists.Equality.Structural ((equalRef h).apply δ eq) ↔
      Lists.Equality.Structural eq :=
  Proofs.structural_iff ..

/-- Compare the parsed body to the full-predicate interpretation of the prover inline. -/
theorem inline_iff :
    (equalRef h).apply δ eq = @Term.value _ D _ _ M (Basic.structural L Q)
      (fun _ => @Ty.denote _ D δ (nominal 0)) ↔ Lists.Equality.Structural eq :=
  (logical_iff L Q (@Ty.denote _ D δ (nominal 0)) _).trans (structural_iff h δ eq)

end Maybe.Source

namespace Either.Source
variable (h : (group old).Realizes D)
variable (δ : TyEnv 2) (f : (δ 0).carrier → (δ 0).carrier → Bool) (g : (δ 1).carrier → (δ 1).carrier → Bool)

theorem equal_rep (x y : (δ 0).carrier ⊕ (δ 1).carrier) :
    (equalRef h).apply δ f g (rep h (k := 0) δ x) (rep h (k := 0) δ y) = sumBy f g x y :=
  Proofs.equal_rep ..

theorem structural_iff :
    Lists.Equality.Structural ((equalRef h).apply δ f g) ↔
      Lists.Equality.Structural f ∧ Lists.Equality.Structural g :=
  Proofs.structural_iff ..

/-- Both payload comparators must recognize equality, even if the types coincide. -/
theorem inline_iff :
    (equalRef h).apply δ f g = @Term.value _ D _ _ M (Basic.structural L Q)
      (fun _ => @Ty.denote _ D δ (nominal 0)) ↔
        Lists.Equality.Structural f ∧ Lists.Equality.Structural g :=
  (logical_iff L Q (@Ty.denote _ D δ (nominal 0)) _).trans (structural_iff h δ f g)

end Either.Source

end Silmaril.Logic.Lem.Library.Structural
