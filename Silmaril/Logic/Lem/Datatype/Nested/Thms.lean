module

public import Silmaril.Logic.Lem.Datatype.Nested.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Shift

/-! # Substitution of a nested unary argument -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested
variable (L : Layout) (A : Type)

def zero : Tree L A 0 ≃ A where
  toFun | .value x => x
  invFun x := .value x
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

theorem join_cut {n} (t : Tree L A (n+1)) : t.cut.join = t := Proofs.join_cut t

theorem cut_join {n} (t : Tree L (Layer L A) n) : t.join.cut = t := Proofs.cut_join t

/-- One application can be moved into the argument at any level,
including when the argument is empty. -/
def shift (n : Nat) : Tree L A (n+1) ≃ Tree L (Layer L A) n where
  toFun := Tree.cut
  invFun := Tree.join
  left_inv x := join_cut _ _ x
  right_inv x := cut_join _ _ x

abbrev Slots (L : Layout) (F : Nat → Type) (n : Nat) (c : Fin L.count) :=
  (j : Fin (L.arity c)) → F (L.depth c j + n)

/-- Moving one level into the type argument preserves the tag and
moves the same level into every field, independently of its depth. -/
theorem shift_node (n : Nat) (c : Fin L.count) (xs : Slots L (Tree L A) (n+1) c) :
    shift L A (n+1) (Tree.node c xs) =
      Tree.node c (fun j => shift L A (L.depth c j + n) (xs j)) := rfl

def node (n : Nat) : Tree L A (n+1) ≃ Σ c, Slots L (Tree L A) n c where
  toFun | .node c xs => ⟨c, xs⟩
  invFun s := .node s.1 s.2
  left_inv := by intro x; cases x; rfl
  right_inv _ := rfl

end Silmaril.Logic.Lem.Datatype.Nested
