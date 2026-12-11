module

public import Silmaril.Logic.Lem.Elaboration.Shape.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Result

/-! # Inverting the common result-key rules for numeric forms -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Numeric.Adapter (ClosedSize)
open Numeric.Vector (vec)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}
    {δ : Locals Γ} {key : Core.Ty ps.length}

/-- Resolution and the typed log determine a unique visible scheme and hidden prefix. -/
theorem VisibleFamily.inputs_unique {p} (x y : VisibleFamily w ns ls p) : x.inputs = y.inputs :=
  Proofs.sameInputs x y

/-- Any grouped specialization of this instance at the same operand keys
has the reader's result, including the specialization used by dictionary search. -/
theorem FamilyFit.result_unique {n e ds} {b : Core.Ty n} (u : FamilyFit w ns ls e ds b) {τ k}
    (h : (u.view.inputs.plain.scheme.body.erase u.sizes).subst τ = ds.foldr Core.Ty.arr k) :
    k = u.fit.result.val :=
  Proofs.sameResult u h

theorem Grouping.vector_items {x xs} (h : Grouping w ns ps ls Γ δ (.vector (x :: xs)) key)
    (amb : ¬TupleShape.clear key) :
    ∃ a, key = vec a (x :: xs).length ∧ ∀ i, Grouping w ns ps ls Γ δ ((x :: xs).get i).val a := by
  cases h with
  | clear hc => exact (amb hc).elim
  | vector _ hh => exact ⟨_, rfl, hh⟩

theorem Grouping.index_source {x i} (h : Grouping w ns ps ls Γ δ (.access x i none) key)
    (amb : ¬TupleShape.clear key) :
    ∃ n lo, Grouping w ns ps ls Γ δ x.val (vec key n) ∧ ClosedSize i lo ∧ lo < n := by
  cases h with
  | clear hc => exact (amb hc).elim
  | index hh hi lt => exact ⟨_, _, hh, hi, lt⟩

theorem Grouping.slice_source {x i j} (h : Grouping w ns ps ls Γ δ (.access x i (some j)) key)
    (amb : ¬TupleShape.clear key) :
    ∃ a n lo hi, key = vec a (hi-lo) ∧ Grouping w ns ps ls Γ δ x.val (vec a n) ∧
      ClosedSize i lo ∧ ClosedSize j hi ∧ lo ≤ hi ∧ hi ≤ n := by
  cases h with
  | clear hc => exact (amb hc).elim
  | slice hh hi hj ordered bound => exact ⟨_, _, _, _, rfl, hh, hi, hj, ordered, bound⟩

end Silmaril.Logic.Lem.Elaboration.Shape
