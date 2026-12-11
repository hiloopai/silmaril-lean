module

public import Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree.Defs
import all Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree.Defs

/-! # Reducing the linked tree function to its tests and ordered projections -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree.Proofs
open Core Library.Structural
open scoped Shallow
section
variable {P : Datatype.Adapter.Prepared} {old : List TypeCtor}
  (c : Source.Checked P (Schema.header old) (Schema.group old))
  {ν : Fin 0 → Nat} {δ : TyEnv 1} (h : (δ 0).carrier = Bool)

-- Keep the unreachable fallback from the first row for kernel conversion.
-- The tag and projection laws below eliminate it on every input.
private def hit (i : Fin 2) (x : Schema.Input P ν δ) : Bool :=
  if Source.test (c.original c.law) c.eq ν δ 0 i x then true else false

private def val (x : Schema.Input P ν δ) : Bool :=
  cast h (Source.project (c.original c.law) c.eq ν δ 0 (0 : Fin 2) x (0 : Fin 1))

private def child (x : Schema.Input P ν δ) (j : Fin 2) : Schema.Input P ν δ :=
  Source.project (c.original c.law) c.eq ν δ 0 (1 : Fin 2) x j

private def nodeTest (x : Schema.Input P ν δ) (a b : Bool) :=
  if Source.test (c.original c.law) c.eq ν δ 0 (1 : Fin 2) x then
    if a then b else false
  else false

private def inner (x : Bool) (y : Schema.Input P ν δ) : Bool :=
  if hit c 0 y then (if val c h y then x else false)
  else if hit c 1 y then x
  else (if val c h y then x else false)

private def rows (x : Schema.Input P ν δ) : Bool :=
  let u := child c x 0
  let v := child c x 1
  if hit c 0 x then val c h x
  else if nodeTest c x (hit c 0 u) true then inner c h (val c h u) v
  else if nodeTest c x (hit c 1 u) (hit c 0 v) then val c h v
  else if nodeTest c x (hit c 1 u) (hit c 1 v) then false
  else val c h x

private theorem tag_leaf (b : Bool) (i : Fin 2) :
    Source.test (c.original c.law) c.eq ν δ 0 i (Schema.leaf c h b) = decide ((0 : Fin 2) = i) := by
  unfold Schema.leaf
  erw [Source.test_eq, c.law.test_make]
  rfl

private theorem tag_node (x y : Schema.Input P ν δ) (i : Fin 2) :
    Source.test (c.original c.law) c.eq ν δ 0 i (Schema.node c x y) = decide ((1 : Fin 2) = i) := by
  unfold Schema.node
  erw [Source.test_eq, c.law.test_make]
  rfl

private theorem val_leaf (b : Bool) : val (ν := ν) c h (Schema.leaf c h b) = b := by
  unfold Schema.leaf val
  erw [Source.project_eq, c.law.select_make, cast_cast, cast_eq]

private theorem child_node (x y : Schema.Input P ν δ) (j : Fin 2) :
    child c (Schema.node c x y) j = if j.val = 0 then x else y := by
  unfold child Schema.node
  erw [Source.project_eq, c.law.select_make]
  rfl

private theorem row_leaf (b : Bool) : rows (ν := ν) c h (Schema.leaf c h b) = b := by
  simp [rows, hit, tag_leaf, val_leaf]

private theorem row_ll (a b : Bool) :
    rows (ν := ν) c h (Schema.node c (Schema.leaf c h a) (Schema.leaf c h b)) = (b && a) := by
  simp [rows, nodeTest, inner, hit, tag_node, tag_leaf, child_node, val_leaf]

private theorem row_ln (b : Bool) (u v : Schema.Input P ν δ) :
    rows c h (Schema.node c (Schema.leaf c h b) (Schema.node c u v)) = b := by
  simp [rows, nodeTest, inner, hit, tag_node, tag_leaf, child_node, val_leaf]

private theorem row_nl (u v : Schema.Input P ν δ) (b : Bool) :
    rows c h (Schema.node c (Schema.node c u v) (Schema.leaf c h b)) = b := by
  simp [rows, nodeTest, hit, tag_node, tag_leaf, child_node, val_leaf]

private theorem row_nn (u v x y : Schema.Input P ν δ) :
    rows c h (Schema.node c (Schema.node c u v) (Schema.node c x y)) = false := by
  simp [rows, nodeTest, hit, tag_node, child_node]

private theorem splitTag (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem forms (u : Schema.Input P ν δ) :
    (∃ b, u = Schema.leaf c h b) ∨ ∃ x y, u = Schema.node c x y := by
  obtain ⟨tag, fields, hu⟩ := c.law.exhaustive ν δ 0 u
  rcases splitTag tag with e | e <;> subst tag
  · refine Or.inl ⟨cast h (fields (0 : Fin 1)), hu.trans ?_⟩
    unfold Schema.leaf
    apply congrArg
    funext i
    have : i = (0 : Fin 1) := Fin.eq_zero i
    subst i
    erw [cast_cast, cast_eq]
  · refine Or.inr ⟨fields (0 : Fin 2), fields (1 : Fin 2), hu.trans ?_⟩
    unfold Schema.node
    apply congrArg
    funext i
    rcases splitTag i with e | e <;> subst i <;> rfl

end

theorem linked_ok : Standard.linkSources .hol _ = .ok linked :=
  files.standard_ok (by decide +kernel)

attribute [local irreducible] linked checked sizes args

private theorem code (x : Value) : choose x = rows (ν := sizes) checked label_eq x := by lem_rfl

attribute [local irreducible] choose

theorem exhaustive (x : Value) : (∃ b, x = leaf b) ∨ ∃ u v, x = node u v :=
  forms checked label_eq x

theorem choose_leaf (b : Bool) : choose (leaf b) = b :=
  (code (leaf b)).trans (row_leaf (ν := sizes) checked label_eq b)

theorem choose_leaves (a b : Bool) : choose (node (leaf a) (leaf b)) = (b && a) :=
  (code (node (leaf a) (leaf b))).trans (row_ll (ν := sizes) checked label_eq a b)

theorem choose_leaf_node (b : Bool) (x y : Value) : choose (node (leaf b) (node x y)) = b :=
  (code (node (leaf b) (node x y))).trans (row_ln checked label_eq b x y)

theorem choose_node_leaf (x y : Value) (b : Bool) : choose (node (node x y) (leaf b)) = b :=
  (code (node (node x y) (leaf b))).trans (row_nl checked label_eq x y b)

theorem choose_nodes (x y z w : Value) : choose (node (node x y) (node z w)) = false :=
  (code (node (node x y) (node z w))).trans (row_nn checked label_eq x y z w)

end Silmaril.Logic.Lem.Pattern.Linker.Examples.Tree.Proofs
