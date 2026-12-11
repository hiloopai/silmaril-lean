module

public import Silmaril.Logic.Lem.Library.Transform.Fold.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Equations
public import Silmaril.Logic.HOL4.FromLem.Basic.Thms
import Silmaril.Logic.Lem.Library.Lists.Fold.Literal.Thms
import all Silmaril.Logic.Lem.Library.Transform.Fold.Defs

/-! # Swapping the list and accumulator in the linked polymorphic fold -/

public section
namespace Silmaril.Logic.Lem.Library.Transform.Fold
open Core Shallow
set_option maxRecDepth 40000

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
variable (δ : TyEnv 2) (f : (δ 0).carrier → (δ 1).carrier → (δ 1).carrier)
  (xs : List (δ 0).carrier) (e : (δ 1).carrier)

theorem swapped : (aliasRef t on).apply δ f xs e = (original t on).apply δ f e xs := by
  rcases on with rfl | rfl <;> lem_rfl

-- Reuse the certificate for List's ordinary compiled recursion.
open Lists.Fold.Literal Recursion.Spine

private def q := (compile (arms .right)).get (by lem_rfl)
private def compiled (δ : TyEnv 2) :=
  @Term.value _ world.types _ _ world.runtime (q.body world.data world.lists) δ

private theorem read_foldr : (original t on).apply δ f e xs = compiled δ f e xs := by
  rcases on with rfl | rfl <;> lem_rfl

/-- Every pair of element and result carriers, combining function and seed. -/
theorem fold_right : (aliasRef t on).apply δ f xs e = xs.foldr f e := by
  rw [swapped, read_foldr, compiled, compiled_value .right q (by lem_rfl)]
  rfl

open HOL4.FromLem

/-- Equality of the two typed terms in both runtime expansions at any instance. -/
theorem targets {n : Nat} (τ : Fin 2 → Ty n) (V : Family.Vocabulary n) :
    Family.family.holds (model t on) (HOL4.FromLem.Basic.comparison V (legacy t on τ) (reordered t on τ)) ∧
    ToIsabelle.family.holds (model t on) (ToIsabelle.comparison (legacy t on τ) (reordered t on τ)) := by
  refine ⟨(HOL4.FromLem.Basic.comparison_iff ..).mpr ?_, (ToIsabelle.comparison_iff ..).mpr ?_⟩
  all_goals intro ρ _; funext g ys z
  all_goals exact swapped t on (fun i => @Ty.denote _ (linked t on).prepared.types ρ (τ i)) g ys z

end Silmaril.Logic.Lem.Library.Transform.Fold
