module

public import Silmaril.Calculi.ForspTypedCategory.Thms
public import Silmaril.Calculi.ForspTypedCategory.Examples.Defs
import Silmaril.Proofs.Calculi.ForspTypedCategory.Separation

/-! # Higher-order actions and two strict distinctions between semantic models -/

public section
namespace Silmaril.Calculi.ForspTypedCategory.Examples

open CategoryTheory ForspTyped
open ForspTyped.Examples (one)
open Forsp.Reference (rules handler env World)

/-- A higher-order arrow acts by function composition. -/
theorem twice_apply (f : one.Meaning → one.Meaning) :
    (semantics.map twice ((), f, ())).2.1 = f ∘ f := rfl

theorem applyFour_spec (n : Int64) : (semantics.map (applyFour n) ((), ())).2 =
    (n * 2 * 2, ()) := rfl

example : (semantics.map (applyFour 5) ((), ())).2 = (20, ()) := rfl

example : (match Forsp.Reference.run 100 (applyFour 5).erase with
    | .done out => some out.stack
    | _ => none) = some [.data 20] := rfl

theorem same_function (n : Int64) : forgetCode.map (direct n) = forgetCode.map (viaPair n) := rfl

/-- Identical initial worlds isolate the difference caused by allocation
during execution from labels assigned by the file loader. -/
theorem pair_allocates (n : Int64) (w : World) :
    Forsp.run rules handler 7 (.start (viaPair n).erase env [] w) =
      .done ⟨env, [.data n], { w with fresh := w.fresh + 1 }⟩ := rfl

theorem direct_preserves (n : Int64) (w : World) :
    Forsp.run rules handler 2 (.start (direct n).erase env [] w) =
      .done ⟨env, [.data n], w⟩ := rfl

/-- Full-store semantics does not factor through equality of typed functions. -/
theorem different_outcomes (n : Int64) :
    Partial.denote rules (Forsp.graph handler) (direct n).erase ≠
      Partial.denote rules (Forsp.graph handler) (viaPair n).erase := Proofs.partial_ne n

theorem forgetCode_not_faithful : ¬ forgetCode.Faithful := by
  intro faithful
  exact different_outcomes 0 (by rw [faithful.map_injective (same_function 0)])

/-- Distinct functions can agree on every ground observation of their
typed continuations, because a shadowed entry is inaccessible. -/
theorem different_histories {n m : Int64} (hne : n ≠ m) :
    forgetCode.map (shadow n) ≠ forgetCode.map (shadow m) := Proofs.shadow_ne hne

theorem same_observations (n m : Int64) {C : Interface} (k : history ⟶ C)
    (hg : C.stack.Ground) (y : C.stack.Meaning) (w : World) :
    Observes (shadow n ≫ k).erase ⟨env, [], w⟩ C.stack y ↔
      Observes (shadow m ≫ k).erase ⟨env, [], w⟩ C.stack y :=
  continuation_agreement (A := start) (x := ((), ())) (st := ⟨env, [], w⟩)
    (shadow n) (shadow m) k (Proofs.shadow_agree n m) ⟨rfl, rfl⟩ hg y

end Silmaril.Calculi.ForspTypedCategory.Examples
