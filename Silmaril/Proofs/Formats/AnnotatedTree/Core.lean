module

public import Silmaril.Formats.AnnotatedTree.Defs

public section

namespace Silmaril.Proofs.Formats.AnnotatedTree

open Silmaril.Formats.AnnotatedTree

universe u v

variable {Ann : Type u} {Tok : Type v}

private theorem binaryTokensAppendLength (tree : BinaryTree Ann Tok) (suffix : List Tok) :
    (tree.tokensAppend suffix).length = suffix.length + tree.tokenCount := by
  induction tree generalizing suffix with
  | token value => rfl
  | node annotation left right ihLeft ihRight =>
      simp [BinaryTree.tokensAppend, BinaryTree.tokenCount, ihLeft, ihRight,
        Nat.add_comm, Nat.add_left_comm]

theorem binaryTokenCount_eq_tokens_length (tree : BinaryTree Ann Tok) :
    tree.tokenCount = tree.tokens.length := by
  simpa [BinaryTree.tokens] using (binaryTokensAppendLength tree []).symm

private theorem naryTokensAppendLength (tree : NaryTree Ann Tok) (suffix : List Tok) :
    (tree.tokensAppend suffix).length = suffix.length + tree.tokenCount := by
  induction tree, suffix using NaryTree.tokensAppend.induct
      (motive_2 := fun trees suffix =>
        (NaryTree.tokensForestAppend trees suffix).length =
          suffix.length + NaryTree.tokenCountForest trees) with
  | case1 value suffix => rfl
  | case2 annotation children suffix ih => exact ih
  | case3 suffix => rfl
  | case4 tree rest suffix ihRest ihTree =>
      simp [NaryTree.tokensForestAppend, NaryTree.tokenCountForest, ihRest, ihTree,
        Nat.add_comm, Nat.add_left_comm]

theorem naryTokenCount_eq_tokens_length (tree : NaryTree Ann Tok) :
    tree.tokenCount = tree.tokens.length := by
  simpa [NaryTree.tokens] using (naryTokensAppendLength tree []).symm

theorem toNary_tokensAppend (tree : BinaryTree Ann Tok) (suffix : List Tok) :
    tree.toNary.tokensAppend suffix = tree.tokensAppend suffix := by
  induction tree generalizing suffix with
  | token value => rfl
  | node annotation left right ihLeft ihRight =>
      simp [BinaryTree.toNary, BinaryTree.tokensAppend, NaryTree.tokensAppend,
        NaryTree.tokensForestAppend, ihLeft, ihRight]

theorem toBinary?_toNary (tree : BinaryTree Ann Tok) :
    tree.toNary.toBinary? = some tree := by
  induction tree with
  | token value => rfl
  | node annotation left right ihLeft ihRight =>
      simp [BinaryTree.toNary, NaryTree.toBinary?, ihLeft, ihRight]

theorem toNary_of_toBinary? {tree : NaryTree Ann Tok} {binary : BinaryTree Ann Tok}
    (h : tree.toBinary? = some binary) : binary.toNary = tree := by
  induction tree using NaryTree.toBinary?.induct generalizing binary with
  | case1 value =>
      simp [NaryTree.toBinary?] at h
      subst binary
      rfl
  | case2 annotation left right ihLeft ihRight =>
      cases hLeft : left.toBinary? <;> cases hRight : right.toBinary? <;>
        simp [NaryTree.toBinary?, hLeft, hRight] at h
      subst binary
      simp [BinaryTree.toNary, ihLeft hLeft, ihRight hRight]
  | case3 annotation children hArity =>
      simp [NaryTree.toBinary?] at h

end Silmaril.Proofs.Formats.AnnotatedTree
