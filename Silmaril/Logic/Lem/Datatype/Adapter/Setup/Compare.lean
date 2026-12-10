module

public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Structural comparison at the boundary between preparation and linking -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter

private def templateEq {n k : Nat} (x y : Template n k) : Decidable (x = y) := by
  cases x <;> cases y
  case param.param i j => exact decidable_of_iff (i = j) (by simp)
  case bool.bool => exact isTrue rfl
  case nat.nat => exact isTrue rfl
  case list.list a b =>
    letI := templateEq a b
    exact decidable_of_iff (a = b) (by simp)
  case arr.arr a b c d | prod.prod a b c d =>
    letI := templateEq a c
    letI := templateEq b d
    exact decidable_of_iff (a = c ∧ b = d) (by simp)
  case named.named c ns ts c' ns' ts' =>
    exact if h : c = c' then by
      subst c'
      letI (i : Fin c.arity) : Decidable (ts i = ts' i) := templateEq (ts i) (ts' i)
      exact decidable_of_iff ((∀ i, ns i = ns' i) ∧ ∀ i, ts i = ts' i)
        (by simp only [Numeric.Ty.named.injEq, heq_eq_eq, true_and, funext_iff])
    else isFalse (fun e => h (Numeric.Ty.named.inj e).1)
  all_goals exact isFalse (by intro h; cases h)
termination_by structural x

private local instance {n k : Nat} : DecidableEq (Template n k) := templateEq

private local instance {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) funext_iff.symm

deriving instance DecidableEq for Source.Profile
deriving instance DecidableEq for Source.Entry
deriving instance DecidableEq for Header
deriving instance DecidableEq for Field
deriving instance DecidableEq for Layout
deriving instance DecidableEq for Body
deriving instance DecidableEq for Group
deriving instance DecidableEq for Schema

end Silmaril.Logic.Lem.Datatype.Adapter
