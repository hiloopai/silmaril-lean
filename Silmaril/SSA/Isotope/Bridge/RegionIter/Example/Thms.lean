module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Example

/-! # Regression: a nested region with a cross-level back edge

- `nested_typed`: the ordinary native typing of `nested` over `Ty α`
  (outer block parameter `unit + unit`, inner block parameter `unit`, one
  exit `unit`).
- `encodeRegion_nested`: the compiled program, checked by `rfl`. It has two
  `iter` loops, the inner one inside the outer loop body, and the inner
  loop's exit to the outer block re-emitted as the outer loop's `inr`.
- `nested_denoteRegion`: in every repaired-class model over `Ty α`, the
  chosen `denoteRegion` of the original nested region is the compiled
  program's arrow after `contextMap`, decoded by `decSum`.
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.Example

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open SSA.FiniteSum (sumTy)
open LetIter.LocallyNameless (Tm)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- The outer block parameter type. -/
abbrev rowT (α : Type) : Fin 1 → Ty α := fun _ => Silmaril.coprod Silmaril.unit Silmaril.unit

/-- The inner block parameter type. -/
abbrev innerT (α : Type) : Fin 1 → Ty α := fun _ => Silmaril.unit

/-- The single outer exit. -/
abbrev exitT (α : Type) : Fin 1 → Ty α := fun _ => Silmaril.unit

theorem nested_typed : LambdaSSA.Region.HasType ([] : List (Ty α)) (nested Φ) (List.ofFn (exitT α)) :=
  .cfg (rowT α) (.br rfl (.inl .unit)) (fun _ => .cfg (innerT α)
    (.case (.var rfl) (.br rfl .unit) (.br rfl .unit)) (fun _ => .br rfl (.inr .unit)))

theorem nested_scoped : (nested Φ).Scoped 1 0 := by
  simp [nested, innerCfg, LambdaSSA.Region.Scoped, LambdaSSA.Tm.Scoped]

theorem encodeRegion_nested :
    encodeRegion (nested Φ) nested_scoped =
      (.case (.case (.inr (.inl (.inl .unit))) (.bv 0)
        (.iter (.bv 0)
          (.case (.bv 0)
            (.case (.case (.case (.bv 0) (.inr (.inl .unit)) (.inl (.inr (.inl .unit)))) (.bv 0)
                (.iter (.bv 0) (.case (.bv 0) (.inl (.inl (.inr .unit))) (.abort (.bv 0)))))
              (.inr (.inl (.bv 0)))
              (.case (.bv 0) (.inl (.inl (.bv 0))) (.abort (.bv 0))))
            (.abort (.bv 0)))))
        (.inl (.bv 0)) (.abort (.bv 0)) : Tm Empty Φ 0) := rfl

/-- In every repaired-class model over free type codes, the nested region
denotes its compiled program. -/
theorem nested_denoteRegion
    (d : LetIter.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) .nil
      (encodeRegion (nested Φ) nested_scoped) (sumTy (exitT α))) :
    ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
      [CartesianMonoidalCategory V] [SymmetricCategory V]
      [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
      [HasFiniteCoproducts V] [HasFiniteCoproducts C]
      [DistributiveTensor V] [DistributivePremonoidalCategory C]
      [Iteration C] [ElgotCategory C] (J : V ⥤ C)
      [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
      (M : LetIter.Semantics.Categorical.TypeModel (Ty α) V) [LetIter.Semantics.Categorical.InstructionModel J M Φ],
      LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J M Φ →
      (∀ R S : V, ∃ e : J.obj R ⊗ J.obj S = J.obj (R ⊗ S),
        Functor.StrongPremonoidal.tensorIso (J := J) R S = eqToIso e) →
      LambdaSSA.Semantics.Categorical.denoteRegion J M (nested_typed (α := α) (Φ := Φ)) =
        J.map (LambdaSSA.Acyclic.contextMap M (.nil : BoundCtx (Ty α) 0)) ≫
          LetIter.Semantics.Categorical.denote J M d ≫ J.map (decSum M (exitT α)) :=
  nested_denoteRegion_proof d

end Silmaril.Isotope.Morphism.SSAIter.Example
