module

public import Silmaril.Logic.Lem.Library.Lists.Equality.Defs
import Silmaril.Proofs.Logic.Lem.Library.Lists.Equality

public section
namespace Silmaril.Logic.Lem.Library.Lists.Equality
variable {α β : Type} {eq : α → α → Bool}

theorem of_basic {D : Core.TypeModel} (δ : Core.TyEnv 1)
    (e : @Core.Val _ D δ Basic.Op.structural.scheme.body) (h : Basic.Op.structural.Law δ e) :
    Structural e := h

theorem listEqual (h : Structural eq) (l r : List α) :
    Classes.Examples.listEqualBy eq l r = true ↔ l = r :=
  Proofs.listEqual h l r

theorem elem (h : Structural eq) (x : α) (xs : List α) : xs.any (eq x) = true ↔ x ∈ xs :=
  Proofs.elem h x xs

theorem prefix_iff (h : Structural eq) (l r : List α) : isPrefixOf eq l r = true ↔ l.IsPrefix r :=
  Proofs.prefix_iff h l r

theorem distinct_iff (h : Structural eq) (xs : List α) : allDistinct eq xs = true ↔ xs.Nodup :=
  Proofs.distinct_iff h xs

/-- Isabelle map_of takes the list first. Earlier keys prevail. -/
theorem lookup_eq [DecidableEq α] (h : Structural eq) (k : α) (xs : List (α × β)) :
    lookupBy eq k xs = xs.lookup k :=
  Proofs.lookup_eq h k xs

theorem deleteFirst_eq [DecidableEq α] (h : Structural eq) (x : α) (xs : List α) :
    deleteFirst (eq x) xs = if x ∈ xs then some (xs.erase x) else none :=
  Proofs.deleteFirst_eq h x xs

theorem delete_eq [DecidableEq α] (h : Structural eq) (x : α) (xs : List α) :
    deleteBy eq x xs = xs.erase x := by
  rw [deleteBy, deleteFirst_eq h]
  split <;> simp_all [List.erase_of_not_mem]

/-- Both PERM and Isabelle list permutation count multiplicities. -/
theorem permutation_iff (h : Structural eq) (xs ys : List α) :
    isPermutationBy eq xs ys = true ↔ xs.Perm ys :=
  Proofs.permutation_iff h xs ys

theorem coarse_equality : isPermutationBy (fun _ _ => true) [false] [true] = true ∧
    ¬ [false].Perm [true] := by simp [isPermutationBy, deleteFirst]

end Silmaril.Logic.Lem.Library.Lists.Equality
