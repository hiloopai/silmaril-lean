module

public import Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Examples.Tree

/-! # All five outcomes of the inferred, linked tree function -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree

theorem linked_ok : Standard.linkSources .hol _ = .ok linked :=
  Proofs.linked_ok

attribute [local irreducible] linked checked sizes args choose

/-- The inferred scheme contains exactly one Boolean argument to the
nominal type constructor and no numeric parameters. -/
theorem tree_eq : tree = .named ((Schema.header []).head 0) Fin.elim0 (fun _ => .bool) := by
  have h : args = fun _ => .bool := funext fun i => (congrArg args (Fin.eq_zero i)).trans args_zero
  have e : sizes = Fin.elim0 := funext fun i => i.elim0
  rw [tree, h, e]

/-- Apply once to the root and then to its children. The five equations
below describe the exported value for trees of arbitrary depth. -/
theorem exhaustive (x : Value) : (∃ b, x = leaf b) ∨ ∃ u v, x = node u v :=
  Proofs.exhaustive x

theorem choose_leaf (b : Bool) : choose (leaf b) = b :=
  Proofs.choose_leaf b

theorem choose_leaves (a b : Bool) : choose (node (leaf a) (leaf b)) = (b && a) :=
  Proofs.choose_leaves a b

theorem choose_leaf_node (b : Bool) (x y : Value) : choose (node (leaf b) (node x y)) = b :=
  Proofs.choose_leaf_node b x y

theorem choose_node_leaf (x y : Value) (b : Bool) : choose (node (node x y) (leaf b)) = b :=
  Proofs.choose_node_leaf x y b

theorem choose_nodes (x y z w : Value) : choose (node (node x y) (node z w)) = false :=
  Proofs.choose_nodes x y z w

end Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree
