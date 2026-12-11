module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Source
public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Thms

/-! # Induction at the qualified names of installed constructors -/

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual
open Core Positive.Branching
variable {H : Header} {G : Group H} {L : Labels G nested} {v : Elaboration.Frame} {h : L.Realizes v.types}

/-- Apply to the inclusion recovered at a qualified lookup by
`Prepared.declaredIn`. Every assignment, tag and field is retained. -/
theorem runtime_make (f : @Pattern.Includes v.types _ _ v.runtime h.model)
    (i : H.Index) (c : G.Tag i) (δ : TyEnv H.params) (xs : @Curried.Args _ v.types _ δ (L.args Adapter.anchor i c)) :
    letI := v.types
    Curried.uncurry δ _ _ (v.runtime _ (f.hom _ (L.ctor i c).2) δ) xs = h.make Adapter.anchor δ i c xs := by
  let _ := v.types
  exact (congrArg (fun m => Curried.uncurry δ (L.args Adapter.anchor i c) (H.self Adapter.anchor i)
    (m _ (L.ctor i c).2 δ) xs) f.agrees).trans (h.ctor_eq _ _ _ _ _)

/-- Closure at each actual qualified occurrence. A missing constructor
cannot discharge the step by vacuity. -/
@[expose] def LinkedClosed (h : L.Realizes v.types) (δ : TyEnv H.params) (P : Predicate v.types Adapter.anchor δ) : Prop :=
  letI := v.types
  (∀ k x, P (.var k) x) ∧ ∀ i c, ∃ name, (G.body i).constructorName c = some name ∧
    ∃ f : @Pattern.Includes v.types _ _ v.runtime h.model,
      v.lookup (H.modulePath ++ [name]) = some ((L.ctor i c).map f.hom) ∧
      ∀ σ xs, (∀ j, P _ (rebase h Adapter.anchor δ σ (slot L i c j) (xs j))) →
        P (.app i σ) (Curried.uncurry (arguments v.types Adapter.anchor δ σ) (L.args Adapter.anchor i c)
          (H.self Adapter.anchor i) (v.runtime _ (f.hom _ (L.ctor i c).2) _) xs)

theorem named {E p d} {b : Branches H nested} (ok : BodyOf E p d b) (c : Fin b.body.count) :
    ∃ x, b.body.constructorName c = some x := by
  cases ok; exact ⟨_, rfl⟩

end Silmaril.Logic.Lem.Datatype.Nested.Mutual
