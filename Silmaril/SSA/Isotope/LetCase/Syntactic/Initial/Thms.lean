module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Coproducts.Thms
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Initial

/-! # The empty type is initial in the native LetCase syntactic category

#7974 left the initial object open. It is derivable in the existing repaired
quotient, with no new rule:

- `eq_abort`: in context `x : empty`, every term `t : A` is exactly
  equivalent (`Equiv`, hence `AbortEquiv`) to `abort x`:
  - `t ~ let₁ (abort x) (lift t)` by pure `letBeta`, since `abort x` is pure;
  - `let₁ (abort x) (lift t) ~ let₁ (abort x) (abort x₁)` by `emptyInitial`;
  - `let₁ (abort x) (abort x₁) ~ abort x` by pure `letBeta`.
  Abort sequencing is not used, and the equivalence relation is unchanged.
- `isInitial`: `emptyObj` (type `empty`) is initial, with `abort x` as the
  unique map to each object.
- `hasFiniteCoproducts`: with #7974's binary coproducts the native category
  has finite coproducts. This is the coproduct interface of `FreydLaws` and of
  distributive premonoidal categories.

Strictness of the initial object and distributivity are not claimed here.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Every one-variable term out of `empty` is `abort` of the variable. -/
theorem eq_abort {A : τ} {t : Tm Empty Φ 1}
    (ht : HasType Φ Γ₀ (.snoc .nil (empty : τ)) t A) :
    Equiv pe Γ₀ (.snoc .nil (empty : τ)) t (.abort (.bv 0)) A :=
  InitialProofs.eq_abort pe ht

/-- The empty type as an object. -/
@[expose] def emptyObj : Obj τ Φ pe := ⟨empty⟩

/-- The map `x ↦ abort x`. -/
@[expose] def abortHom (X : Obj τ Φ pe) : emptyObj pe ⟶ X :=
  Quotient.mk _ ⟨.abort (.bv 0), .abort .bv⟩

theorem eq_abortHom {X : Obj τ Φ pe} (f : emptyObj pe ⟶ X) : f = abortHom pe X :=
  Quotient.inductionOn f fun a => Quotient.sound (Refinement.equiv (eq_abort pe a.2))

/-- **`empty` is initial.** -/
@[expose] def isInitial : IsInitial (emptyObj (τ := τ) (Φ := Φ) pe) :=
  IsInitial.ofUniqueHom (fun X => abortHom pe X) (fun _ f => eq_abortHom pe f)

instance hasInitial : HasInitial (Obj τ Φ pe) := (isInitial (τ := τ) (Φ := Φ) pe).hasInitial

/-- **The native category has finite coproducts.** -/
instance hasFiniteCoproducts : HasFiniteCoproducts (Obj τ Φ pe) :=
  hasFiniteCoproducts_of_has_binary_and_initial

end Silmaril.Isotope.LetCase.Syntactic
