module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenCompleteness.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenCompleteness.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenTheory.Example.Thms

/-! # Regression: open refinement in all lawful coin models

Over the free name `x : unit` and a bound `y : unit`:
- `caseFlip_modelValid`: every lawful model of the substitution-closed coin
  theory `caseFlip` satisfies `let z = x in inl () ≤ let z = x in flip ()`,
  under the binder;
- `flipAt_modelValid`: every lawful model of the single closed instance
  `y : unit ⊢ inl y ⊑ flip y` (not substitution-closed) satisfies
  `inl x ≤ flip x` at the free name `x`. The bound variable of the axiom is
  interpreted by the free name, a typed pure interpretation.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenCompletenessExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement)
open LetIter.Semantics.Categorical.Ordered.SetModel (Coin)
open OpenExample (Γx βy nameResolved_Γx)
open CoinExample (caseFlip caseFlip_substClosed)

local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

theorem caseFlip_modelValid :
    OpenModelValid false caseFlip Γx βy (.let₁ (.fv "x") (.inl .unit))
      (.let₁ (.fv "x") (.op .flip .unit)) C2 :=
  open_modelValid_of_refinement false
    (.let₁ (Refinement.refl (.fv rfl))
      (.primitive (Or.inl (.interp (σ := Fin.elim0)
        (show caseFlip .nil (.inl .unit) (.op .flip .unit) C2 from ⟨rfl, rfl, rfl⟩)
        (.inl .unit) (.op .unit) (fun i => i.elim0) (fun i => i.elim0))) (.inl .unit) (.op .unit)))

theorem flipAt_modelValid :
    OpenModelValid false FlipAt Γx βy (.inl (.fv "x")) (.op .flip (.fv "x")) C2 :=
  (open_closure_refinement_iff_modelValid false nameResolved_Γx (.inl (.fv rfl)) (.op (.fv rfl))).1
    (.primitive (Or.inl (.interp (β₀ := .snoc .nil Silmaril.unit) (β := βy)
      (σ := fun _ => .fv "x")
      (SubstClosure.base FlipAt.mk (.inl .bv) (.op .bv)) (.inl .bv) (.op .bv)
      (fun i => Fin.cases (.fv (Γ := Γx) rfl) (fun j => j.elim0) i) (fun _ => .fv)))
      (.inl (.fv rfl)) (.op (.fv rfl)))

end Silmaril.Isotope.LetCase.Syntactic.OpenCompletenessExample
