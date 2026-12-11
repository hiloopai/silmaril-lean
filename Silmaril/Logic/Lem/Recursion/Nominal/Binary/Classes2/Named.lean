module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Equations and descent for the constructors resolved by name in Classes2 -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2
open Core Elaboration
open Datatype.Adapter (Schema)
open scoped Shallow
set_option maxRecDepth 40000
attribute [local irreducible] prepared source linked
variable (isa : Bool)

/-- Equality of lookups ties the specialization to the function in `translated`. -/
theorem same_function : HEq (counted isa).fn.sym (linked isa).fn.sym :=
  (Sigma.mk.inj (Option.some.inj ((counted isa).fn.found.symm.trans (linked isa).fn.found))).2

def leaf := (Library.Lists.Inline.Check.resolve (world isa) ["Classes2", "Leaf"] (Tree.param.arr Count.tree)).get
  (by cases isa <;> lem_rfl)
def node := (Library.Lists.Inline.Check.resolve (world isa) ["Classes2", "Node"]
  (Count.tree.arr (Count.tree.arr Count.tree))).get (by cases isa <;> lem_rfl)

-- Identify the original allocation before transporting across equality of
-- the field tables and the two empty size vectors.
private def schema := (((prepared isa).groups.families.find?
  (fun f => f.first == ["Classes2", "bintree"])).get (by cases isa <;> lem_rfl)).schema
attribute [local irreducible] schema

private theorem layout : schema isa = (binary (tree isa).old).schema :=
  of_decide_eq_true (inst := Schema.layoutEq _ _) (by cases isa <;> lem_rfl)

private theorem hs : (schema isa).group.Realizes (world isa).types :=
  (congrArg (fun a : Schema => a.group.Realizes (world isa).types) (layout isa)).mpr (realizes isa)

private def ctor (D : TypeModel) (schema : Schema) (h : schema.group.Realizes D)
    (x : String) (s : Scheme) : Option (∀ δ : TyEnv s.arity, @Val _ D δ s.body) := do
  let k := ["Classes2", x]
  let some z := Datatype.Adapter.names [k] schema.group k | none
  if e : z.1 = s then return e ▸ h.model _ z.2.2 else none

private theorem givenLeaf : some (leaf isa).value = ctor _ (schema isa) (hs isa) "Leaf"
    ⟨1, Tree.param.arr Count.tree⟩ := by cases isa <;> lem_rfl

private theorem givenNode : some (node isa).value = ctor _ (schema isa) (hs isa) "Node"
    ⟨1, Count.tree.arr (Count.tree.arr Count.tree)⟩ := by cases isa <;> lem_rfl

private theorem ctor_congr {D} {a b : Schema} (e : a = b)
    (h : a.group.Realizes D) (g : b.group.Realizes D) x s :
    ctor D a h x s = ctor D b g x s := by cases e; rfl

variable {D : TypeModel} {old : List TypeCtor} (h : (Count.family old).Realizes D)
private def canonical (ν : Fin 0 → Nat) (c : Fin 2) (s : Scheme) :
    Option (∀ δ : TyEnv s.arity, @Val _ D δ s.body) :=
  let G := Count.family old
  let z := Datatype.Group.Sym.op (G := G) ν Count.root c .ctor
  if e : ⟨1, G.ctorTy ν Count.root c⟩ = s then some (e ▸ h.model _ z) else none

private theorem expected (c : Bool) (s : Scheme) :
    ctor D (binary old).schema h (if c then "Node" else "Leaf") s =
      canonical h Fin.elim0 (if c then Count.node else Count.leaf) s := by
  rw [show (Fin.elim0 : Fin 0 → Nat) = Datatype.Adapter.anchor from Subsingleton.elim _ _]
  cases c <;> rfl

private theorem leaf_model :
    (leaf isa).value =
      (realizes isa).model _ (.op (G := Count.family (tree isa).old) Fin.elim0 Count.root Count.leaf .ctor) := by
  have got := (givenLeaf isa).trans (ctor_congr (layout isa) (hs isa) (realizes isa) _ _)
  exact Option.some.inj (got.trans (expected (realizes isa) false _))

private theorem node_model :
    (node isa).value =
      (realizes isa).model _ (.op (G := Count.family (tree isa).old) Fin.elim0 Count.root Count.node .ctor) := by
  have got := (givenNode isa).trans (ctor_congr (layout isa) (hs isa) (realizes isa) _ _)
  exact Option.some.inj (got.trans (expected (realizes isa) true _))

variable (δ : TyEnv 1)
abbrev Bintree := @Val 1 (world isa).types δ Count.tree

theorem leaf_eq (v : (δ 0).carrier) :
    (leaf isa).value δ v = (binary (tree isa).old).ofLeaf (realizes isa) δ v := by
  rw [leaf_model]
  exact (realizes isa).ctor_eq (ν := Fin.elim0) (δ := δ) (i := Count.root) (c := Count.leaf) (fun _ => v)

theorem node_eq (l r : Bintree isa δ) :
    (node isa).value δ l r = (binary (tree isa).old).ofNode (realizes isa) δ l r := by
  rw [node_model]
  exact (realizes isa).ctor_eq (ν := Fin.elim0) (δ := δ) (i := Count.root) (c := Count.node) (Fin.cases l (fun _ => r))

theorem descent (l r : Bintree isa δ) :
    Child (realizes isa) Fin.elim0 δ ⟨Count.root, l⟩ ⟨Count.root, (node isa).value δ l r⟩ ∧
    Child (realizes isa) Fin.elim0 δ ⟨Count.root, r⟩ ⟨Count.root, (node isa).value δ l r⟩ := by
  rw [node_eq]
  exact (binary (tree isa).old).descent (realizes isa) δ l r

variable (d : @Val 1 (world isa).types δ weight)

theorem count_leaf (v : (δ 0).carrier) : (counted isa).fn.value δ d ((leaf isa).value δ v) = d.1 v := by
  rw [(counted isa).value, leaf_eq]
  exact (binary (tree isa).old).at_leaf (realizes isa) δ .nat d.1 Nat.add v

theorem count_node (l r : Bintree isa δ) :
    (counted isa).fn.value δ d ((node isa).value δ l r) =
      Nat.add ((counted isa).fn.value δ d l) ((counted isa).fn.value δ d r) := by
  rw [(counted isa).value, node_eq]
  exact (binary (tree isa).old).at_node (realizes isa) δ .nat d.1 Nat.add l r

/-- Changing the left call to a call on the parent admits no total
solution as soon as the chosen dictionary has a positively weighted leaf. -/
theorem no_parent_solution (v : (δ 0).carrier) (positive : Nat.lt 0 (d.1 v)) :
    ¬ ∃ f : Bintree isa δ → Nat,
      (∀ x, f ((leaf isa).value δ x) = d.1 x) ∧
      (∀ l r, f ((node isa).value δ l r) = f ((node isa).value δ l r) + f r) := by
  rintro ⟨f, tip, fork⟩
  have e := fork ((leaf isa).value δ v) ((leaf isa).value δ v)
  exact (Nat.ne_of_lt (Nat.lt_add_of_pos_right ((tip v).symm ▸ positive))) e

end Silmaril.Logic.Lem.Recursion.Nominal.Binary.Classes2
