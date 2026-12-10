module

public import Silmaril.Calculi.ForspTypedCategory.Erasure.Defs
import Silmaril.Proofs.Calculi.ForspTypedCategory.Comparison

/-! # The span from related inputs to typed and untyped semantics -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory ForspTyped Forsp.Reference

variable {A B : Interface}

/-- Erasure and the extensional quotient are jointly faithful. -/
theorem erasure_ext (f g : A ⟶ B) (he : erasure.map f = erasure.map g)
    (ha : forgetCode.map f = forgetCode.map g) : f = g := by
  apply arrow_ext f g _ ((forgetCode_eq _ _).mp ha)
  rw [← eraseProgram_body f, ← eraseProgram_body g]
  exact congrArg ForspCategory.Program.body he

theorem concrete_iff (f : A ⟶ B) (z : Realization A) (r : Partial.Outcome String Int64 Prim World) :
    (Except.ok z.store, r) ∈ (concrete.map f).rel ↔ r = .ok (lift f z).store :=
  Proofs.concrete_iff f z r

/-- Projection to the live store commutes with the full untyped relation,
including its fault behaviour. Together with `toMeaning` this gives two
natural transformations out of the functor of realizations. -/
noncomputable def toStore : realizations ⋙ RelCat.graphFunctor ⟶ concrete where
  app := storeGraph
  naturality _ _ f := by exact Proofs.natural f

/-- The ground stack view is precisely the graph of the typed stack
action restricted to inputs admitting a runtime representative. -/
theorem stackView_iff (f : A ⟶ B) (hg : B.stack.Ground) (x : A.Space) (y : B.stack.Meaning) :
    (stackView A B).observe (ForspCategory.denote rules (Forsp.graph handler) (eraseProgram f)) x y ↔
      (∃ st, Related A.ctx A.stack x st) ∧ (semantics.map f x).2 = y :=
  Proofs.stackView_iff f hg x y

end Silmaril.Calculi.ForspTypedCategory
