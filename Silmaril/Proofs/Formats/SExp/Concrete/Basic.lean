module

public import Silmaril.Formats.SExp.Concrete.Defs

public section

namespace Silmaril.Proofs.Formats.SExp.Concrete

open Silmaril.Formats
open Silmaril.Formats.AnnotatedTree

universe u

variable {α : Type u}

/-! ## Proper S-expressions ≃ untagged n-ary trees -/

/-- Viewing a list node built by `SExp.ofList` as an annotated tree distributes
over the children. -/
theorem toNary_ofList (xs : List (SExp α)) :
    SExp.toNary (SExp.ofList xs) = NaryTree.node () (xs.map SExp.toNary) := by
  simp only [SExp.ofList, SExp.toNary]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_map]

theorem ofNary_toNary (e : SExp α) : SExp.ofNary (SExp.toNary e) = e := by
  induction e with
  | atom a => simp only [SExp.toNary, SExp.ofNary]
  | list n children ih =>
      simp only [SExp.toNary, SExp.ofNary, List.map_ofFn, Function.comp_def, ih]
      exact (SExp.equivAtomOrList α).left_inv (.list n children)

theorem toNary_ofNary (t : NaryTree Unit α) : SExp.toNary (SExp.ofNary t) = t := by
  induction t using SExp.ofNary.induct with
  | case1 a => simp only [SExp.ofNary, SExp.toNary]
  | case2 ann children ih =>
      cases ann
      simp only [SExp.ofNary]
      rw [toNary_ofList, List.map_map]
      congr 1
      conv_rhs => rw [← List.map_id children]
      apply List.map_congr_left
      intro c hc
      exact ih c hc

/-! ## Binary trees ≃ untagged annotated binary trees -/

theorem toTree2_toBinaryTree {β : Type u} (b : Tree2 β) :
    (b.toBinaryTree).toTree2 = b := by
  induction b with
  | atom v => rfl
  | cons l r ihl ihr => rw [Tree2.toBinaryTree, BinaryTree.toTree2, ihl, ihr]

theorem toBinaryTree_toTree2 {β : Type u} (t : BinaryTree Unit β) :
    (t.toTree2).toBinaryTree = t := by
  induction t with
  | token v => rfl
  | node a l r ihl ihr =>
      cases a
      rw [BinaryTree.toTree2, Tree2.toBinaryTree, ihl, ihr]

/-! ## Dotted S-expressions ≃ untagged annotated binary trees -/

theorem ofBinary_toBinary (x : SExp2 α) : SExp2.ofBinary (SExp2.toBinary x) = x := by
  rw [SExp2.toBinary, SExp2.ofBinary, toTree2_toBinaryTree, SExp2.ofTreeOption_toTreeOption]

theorem toBinary_ofBinary (t : BinaryTree Unit (Option α)) :
    SExp2.toBinary (SExp2.ofBinary t) = t := by
  rw [SExp2.ofBinary, SExp2.toBinary, SExp2.toTreeOption_ofTreeOption, toBinaryTree_toTree2]

/-! ## CST → AST span erasure -/

/-- Erasing a spanned CST's source spans and viewing it as an annotated tree is
the same as erasing the annotations directly: the CST → AST erasure is coherent
with the n-ary adapter. -/
theorem toNary_ofSpanned (t : SpannedSExp α) :
    SExp.toNary (SExp.ofSpanned t) = t.eraseAnn := by
  rw [SExp.ofSpanned, toNary_ofNary]

end Silmaril.Proofs.Formats.SExp.Concrete
