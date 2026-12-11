module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Targets.Native.NatMatch.Power

/-! # Reinterpreting the test and multiplication in binary powering -/

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core
variable {α β : Type} (s t : Nat → Bool)

/-- A relation preserved by the two operations suffices. It need
not be the graph of a bijection or even be total. -/
theorem square_related (R : α → β → Prop) (m : α → α → α) (u : β → β → β)
    (test : ∀ n, 2 ≤ n → s n = t n)
    (op : ∀ {x y x' y'}, R x x' → R y y' → R (m x y) (u x' y'))
    {a b : α} {a' b' : β} (ha : R a a') (hb : R b b') (n : Nat) :
    R (square s m a b n) (square t u a' b' n) :=
  Proofs.square_related s t R m u test op ha hb n

/-- Agreement of the entire higher-order functions. On a nontrivial
carrier some operation distinguishes any disagreement after exponent one. -/
theorem square_eq_iff :
    @square α s = @square α t ↔ Subsingleton α ∨ ∀ n, 2 ≤ n → s n = t n :=
  Proofs.square_eq_iff s t

/-- Under a validating interpretation of the original rows, the
native model criteria apply to the proposed reference algorithm
exactly under this condition at the assignment. -/
theorem Arms.square_iff {I : TypeModel} {F : Fragment} (e : Arms F .square)
    {M : Model F} {g : Hom Data.fragment F} (std : M.reduct g = Data.model)
    {test : Input F .bool} (ok : (Program.square test).Validates M e) (δ : TyEnv 1) :
    Native.Determines (e.operator g) (M.sum Pattern.Primitives.model) δ (square t) ↔
      Subsingleton (δ 0).carrier ∨ ∀ n, 2 ≤ n → predicate M δ test n = t n := by
  rw [← square_eq_iff]
  have u := e.determines std δ _ ok
  exact ⟨fun h => (h _).mp ((u _).mpr rfl), fun h => h ▸ u⟩

end Silmaril.Logic.Lem.Recursion.NatMatch
