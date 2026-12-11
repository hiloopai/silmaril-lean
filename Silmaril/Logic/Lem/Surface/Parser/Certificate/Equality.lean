module
public import Silmaril.Logic.Lem.Surface.Syntax.Defs

/-! # Exact equality of located surface trees -/

public section
namespace Silmaril.Logic.Lem.Surface

deriving instance DecidableEq for Position
deriving instance DecidableEq for Span
deriving instance DecidableEq for Located
deriving instance DecidableEq for Param, Path, Literal, Target, Targets, ModuleAction, Component, Fixity, ClaimKind

-- Each node compares its immediate children using a decider on strictly
-- smaller trees. Encoding the bound as a predicate (Eq (sizeOf a) at
-- the root) keeps the sizes erased even in the nested list deciders.
private class Below (n : outParam (Nat → Prop)) (α : Type) [SizeOf α] where
  test (x y : α) : (∀ k, n k → sizeOf x < k) → Decidable (x = y)

private instance {n : Nat → Prop} {α : Type} [SizeOf α] [Below n α] : Below n (Located α) where
  test a b h := by
    cases a; cases b
    rename_i s x t y
    have _ := Below.test x y (by intro k hk; specialize h k hk; simp at h; omega)
    exact decidable_of_iff _ (Located.mk.injEq ..).to_iff.symm

private def liftDec {p q : Prop} (h : p ↔ q) (d : Decidable q) : Decidable p :=
  @decidable_of_iff' p q h d

variable {n : Nat → Prop} {α β : Type} [SizeOf α] [SizeOf β]

private def listBelow [Below n α] (a b : List α) (h : ∀ k, n k → sizeOf a < k) : Decidable (a = b) :=
  match a, b with
  | [], [] => .isTrue rfl
  | [], _ :: _ | _ :: _, [] => .isFalse (by intro e; cases e)
  | x :: xs, y :: ys =>
    letI := Below.test x y (by intro k hk; specialize h k hk; simp at h; omega)
    letI := listBelow xs ys (by intro k hk; specialize h k hk; simp at h; omega)
    decidable_of_iff _ (List.cons.injEq ..).to_iff.symm
termination_by structural a

private instance [Below n α] : Below n (List α) := ⟨listBelow⟩

private instance [DecidableEq α] [Below n β] : Below n (α × β) where
  test a b h := by
    cases a; cases b; rename_i s x t y
    have _ := Below.test x y (by intro k hk; specialize h k hk; simp at h; omega)
    exact decidable_of_iff _ (Prod.mk.injEq ..).to_iff.symm

private instance [Below n α] : Below n (Option α) where
  test a b h := by
    cases a <;> cases b <;> first | exact .isTrue rfl | (apply Decidable.isFalse; intro e; contradiction) | skip
    rename_i x y
    have _ := Below.test x y (by intro k hk; specialize h k hk; simp at h; omega)
    exact decidable_of_iff _ (Option.some.injEq ..).to_iff.symm

-- Disjoint constructors are unequal. For equal constructors use injectivity
-- and decide each field, descending through the recursive ones.
local macro "compareNodes " a:ident b:ident t:term:max : tactic => `(tactic|
  (cases ($a) <;> cases ($b) <;> first | exact .isTrue rfl | (apply Decidable.isFalse; intro h; contradiction) | skip
   all_goals
     apply liftDec
     · simp <;> rfl
     · repeat' first
       | infer_instance
       | refine @instDecidableAnd _ _ ?_ ?_
       | exact Below.test _ _ $t))

private def lengthLayer (a b : LengthNode) [Below (Eq (sizeOf a)) LengthNode] : Decidable (a = b) := by
  compareNodes a b (by intro k hk; subst k; simp <;> omega)

private def lengthEq (a b : LengthNode) : Decidable (a = b) :=
  @lengthLayer a b ⟨fun x y _h => lengthEq x y⟩
termination_by sizeOf a
decreasing_by exact _h _ rfl

@[no_expose] instance : DecidableEq LengthNode := lengthEq

private def typeLayer (a b : TypeNode) [Below (Eq (sizeOf a)) TypeNode] : Decidable (a = b) := by
  compareNodes a b (by intro k hk; subst k; simp <;> omega)

private def typeEq (a b : TypeNode) : Decidable (a = b) :=
  @typeLayer a b ⟨fun x y _h => typeEq x y⟩
termination_by sizeOf a
decreasing_by exact _h _ rfl

@[no_expose] instance : DecidableEq TypeNode := typeEq

deriving instance DecidableEq for RangeConstraint, Quantification, Scheme, TypeBody, TypeDef, Method, Relation

private def patternLayer (a b : PatternNode) [Below (Eq (sizeOf a)) PatternNode] : Decidable (a = b) := by
  compareNodes a b (by intro k hk; subst k; simp <;> omega)

private def patternEq (a b : PatternNode) : Decidable (a = b) :=
  @patternLayer a b ⟨fun x y _h => patternEq x y⟩
termination_by sizeOf a
decreasing_by exact _h _ rfl

@[no_expose] instance : DecidableEq PatternNode := patternEq

deriving instance DecidableEq for BindingHead, Binding, Binder

private instance [Below n α] : Below n (Binding α) where
  test a b h := by compareNodes a b (by intro k hk; specialize h k hk; simp at h; omega)

private instance [Below n α] : Below n (Binder α) where
  test a b h := by compareNodes a b (by intro k hk; specialize h k hk; simp at h; omega)

private def exprLayer (a b : ExprNode) [Below (Eq (sizeOf a)) ExprNode] : Decidable (a = b) := by
  compareNodes a b (by intro k hk; subst k; simp <;> omega)

private def exprEq (a b : ExprNode) : Decidable (a = b) :=
  @exprLayer a b ⟨fun x y _h => exprEq x y⟩
termination_by sizeOf a
decreasing_by exact _h _ rfl

@[no_expose] instance : DecidableEq ExprNode := exprEq

deriving instance DecidableEq for ValueDef, Rule, TermRep, Directive

private def declLayer (a b : DeclNode) [Below (Eq (sizeOf a)) DeclNode] : Decidable (a = b) := by
  compareNodes a b (by intro k hk; subst k; simp <;> omega)

private def declEq (a b : DeclNode) : Decidable (a = b) :=
  @declLayer a b ⟨fun x y _h => declEq x y⟩
termination_by sizeOf a
decreasing_by exact _h _ rfl

@[no_expose] instance : DecidableEq DeclNode := declEq

end Silmaril.Logic.Lem.Surface
