module

public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch
import all Init.Data.List.Sort.Basic

/-! # Ordering inferred dictionary parameters at the Lem interface -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter

/-- Lem enumerates residual constraints by module path, class name
and parameter. Parameters here use their inferred indices. -/
def requirementOrder {n} (x y : Requirement n) : Bool :=
  match compare x.cls.path.dropLast y.cls.path.dropLast with
  | .lt => true
  | .gt => false
  | .eq => match compare x.cls.path.getLast? y.cls.path.getLast? with
    | .lt => true
    | .gt => false
    | .eq => x.param.val ≤ y.param.val

def orderedRequirements.triple {α} (le : α → α → Bool) (x y z : α) : List α :=
  let insert := fun a b => if le a z then a :: (if le b z then [b,z] else [z,b]) else [z,a,b]
  if le x y then insert x y else insert y x

private theorem order3 {α} (le : α → α → Bool) (x y z : α) :
    [x,y,z].mergeSort le = orderedRequirements.triple le x y z := by
  rw [show [x,y,z] = [x,y] ++ [z] from rfl, List.mergeSort_append _ _ (by simp) (by simp),
    List.mergeSort_pair, List.mergeSort_singleton]
  unfold orderedRequirements.triple; split <;> simp [List.merge]

/-- Small dictionary tables reduce directly in kernel proofs of linked exports. -/
def orderedRequirements {n} (xs : List (Requirement n)) :=
  match xs with
  | [] | [_] => xs
  | [x, y] => if requirementOrder x y then xs else [y, x]
  | [x, y, z] => orderedRequirements.triple requirementOrder x y z
  | _ => xs.mergeSort requirementOrder

theorem orderedRequirements_eq {n} (xs : List (Requirement n)) :
    orderedRequirements xs = xs.mergeSort requirementOrder := by
  unfold orderedRequirements
  split <;> simp only [List.mergeSort_nil, List.mergeSort_singleton, List.mergeSort_pair, order3]

theorem orderedRequirements_perm {n} (xs : List (Requirement n)) :
    (orderedRequirements xs).Perm xs := by
  rw [orderedRequirements_eq]; exact List.mergeSort_perm ..

/-- Preserve existing plain inference outside collection interfaces.
A declared signature never consults this predicate. -/
def ordersCollections {n} : List (Requirement n) → Bool
  | [] | [_] => false
  | xs => xs.any (fun r => r.cls.path == setTypeKey)

def collectionRequirements {n} (xs : List (Requirement n)) :=
  if ordersCollections xs then orderedRequirements xs else xs

theorem collectionRequirements_perm {n} (xs : List (Requirement n)) :
    (collectionRequirements xs).Perm xs := by
  unfold collectionRequirements; split
  · exact orderedRequirements_perm _
  · exact .refl _

end Silmaril.Logic.Lem.Classes.Adapter
