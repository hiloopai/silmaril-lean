module

public import Silmaril.Formats.TokenTree.Defs

public section

namespace Silmaril.Proofs.Formats.TokenTree

open Silmaril.Formats
open Silmaril.Formats.AnnotatedTree
open Silmaril.Formats.Tokenization

universe u v w

variable {Ann : Type u} {Ann' : Type w} {Tok : Type v}

/-! ## Structural yield lemmas for binary trees -/

theorem binaryTokensAppend_eq (tree : BinaryTree Ann Tok) (suffix : List Tok) :
    tree.tokensAppend suffix = tree.tokens ++ suffix := by
  induction tree generalizing suffix with
  | token value => rfl
  | node annotation left right ihLeft ihRight =>
      show left.tokensAppend (right.tokensAppend suffix) = _
      rw [ihLeft, ihRight, ← List.append_assoc]
      congr 1
      show left.tokens ++ right.tokens = (BinaryTree.node annotation left right).tokensAppend []
      rw [BinaryTree.tokensAppend, ihLeft, ihRight, List.append_nil]

theorem binaryTokens_node (annotation : Ann) (left right : BinaryTree Ann Tok) :
    (BinaryTree.node annotation left right).tokens = left.tokens ++ right.tokens := by
  show (BinaryTree.node annotation left right).tokensAppend [] = left.tokens ++ right.tokens
  rw [BinaryTree.tokensAppend, binaryTokensAppend_eq, binaryTokensAppend_eq, List.append_nil]

theorem binaryTokensAppend_head? (tree : BinaryTree Ann Tok) (suffix : List Tok) :
    (tree.tokensAppend suffix).head? = some tree.firstToken := by
  induction tree generalizing suffix with
  | token value => rfl
  | node annotation left right ihLeft _ =>
      simpa [BinaryTree.tokensAppend, BinaryTree.firstToken] using ihLeft (right.tokensAppend suffix)

theorem binaryTokens_head? (tree : BinaryTree Ann Tok) :
    tree.tokens.head? = some tree.firstToken :=
  binaryTokensAppend_head? tree []

theorem binaryTokens_ne_nil (tree : BinaryTree Ann Tok) : tree.tokens ≠ [] := by
  intro h
  have := binaryTokens_head? tree
  rw [h] at this
  simp at this

theorem binaryTokens_getLast? (tree : BinaryTree Ann Tok) :
    tree.tokens.getLast? = some tree.lastToken := by
  induction tree with
  | token value => rfl
  | node annotation left right _ ihRight =>
      rw [binaryTokens_node, List.getLast?_append, ihRight, BinaryTree.lastToken, Option.some_or]

/-! ## Boundary abstractions over yielded sequences -/

theorem boundary?_eq_some_iff {left right : List Tok} {a b : Tok} :
    TokenTree.boundary? left right = some (a, b) ↔ TokenTree.IsBoundary left right a b := by
  unfold TokenTree.boundary? TokenTree.IsBoundary
  cases left.getLast? <;> cases right.head? <;> simp [Prod.ext_iff]

theorem boundary?_isSome_iff {left right : List Tok} :
    (TokenTree.boundary? left right).isSome ↔ left ≠ [] ∧ right ≠ [] := by
  rw [← List.getLast?_isSome, ← List.isSome_head?]
  unfold TokenTree.boundary?
  rcases left.getLast? with _ | a <;> rcases right.head? with _ | b <;> simp

/-! ## Boundary at a binary internal node -/

theorem subtrees_isBoundary (left right : BinaryTree Ann Tok) :
    TokenTree.IsBoundary left.tokens right.tokens left.lastToken right.firstToken :=
  ⟨binaryTokens_getLast? left, binaryTokens_head? right⟩

theorem subtrees_boundary?_eq (left right : BinaryTree Ann Tok) :
    TokenTree.boundary? left.tokens right.tokens =
      some (BinaryTree.nodeBoundary left right) := by
  rw [boundary?_eq_some_iff]
  exact subtrees_isBoundary left right

/-! ## Annotation relabelling preserves yield and structure -/

theorem binaryMapAnnotation_tokens (f : Ann → Ann') (tree : BinaryTree Ann Tok) :
    (tree.mapAnnotation f).tokens = tree.tokens := by
  induction tree with
  | token value => rfl
  | node annotation left right ihLeft ihRight =>
      rw [BinaryTree.mapAnnotation, binaryTokens_node, binaryTokens_node, ihLeft, ihRight]

theorem binaryMapAnnotation_tokenCount (f : Ann → Ann') (tree : BinaryTree Ann Tok) :
    (tree.mapAnnotation f).tokenCount = tree.tokenCount := by
  rw [BinaryTree.tokenCount_eq_tokens_length, BinaryTree.tokenCount_eq_tokens_length,
    binaryMapAnnotation_tokens]

theorem binaryMapAnnotation_toNary (f : Ann → Ann') (tree : BinaryTree Ann Tok) :
    (tree.mapAnnotation f).toNary = tree.toNary.mapAnnotation f := by
  induction tree with
  | token value => rfl
  | node annotation left right ihLeft ihRight =>
      simp [BinaryTree.mapAnnotation, BinaryTree.toNary, NaryTree.mapAnnotation,
        NaryTree.mapAnnotationForest, ihLeft, ihRight]

theorem naryMapTokensAppend (f : Ann → Ann') (tree : NaryTree Ann Tok) (suffix : List Tok) :
    (tree.mapAnnotation f).tokensAppend suffix = tree.tokensAppend suffix := by
  induction tree, suffix using NaryTree.tokensAppend.induct
      (motive_2 := fun children suffix =>
        NaryTree.tokensForestAppend (NaryTree.mapAnnotationForest f children) suffix =
          NaryTree.tokensForestAppend children suffix) with
  | case1 value suffix => rfl
  | case2 annotation children suffix ih =>
      simpa [NaryTree.mapAnnotation, NaryTree.tokensAppend] using ih
  | case3 suffix => rfl
  | case4 tree rest suffix ihRest ihTree =>
      simp [NaryTree.mapAnnotationForest, NaryTree.tokensForestAppend, ihRest, ihTree]

theorem naryMapAnnotation_tokens (f : Ann → Ann') (tree : NaryTree Ann Tok) :
    (tree.mapAnnotation f).tokens = tree.tokens :=
  naryMapTokensAppend f tree []

theorem naryMapAnnotation_tokenCount (f : Ann → Ann') (tree : NaryTree Ann Tok) :
    (tree.mapAnnotation f).tokenCount = tree.tokenCount := by
  rw [NaryTree.tokenCount_eq_tokens_length, NaryTree.tokenCount_eq_tokens_length,
    naryMapAnnotation_tokens]

/-! ## Recursive re-annotation from yielded sequences -/

theorem binaryReannotate_tokens (f : List Tok → List Tok → Ann') (tree : BinaryTree Ann Tok) :
    (tree.reannotate f).tokens = tree.tokens := by
  induction tree with
  | token value => rfl
  | node annotation left right ihLeft ihRight =>
      rw [BinaryTree.reannotate, binaryTokens_node, binaryTokens_node, ihLeft, ihRight]

theorem binaryAnnotateByBoundary_tokens (tree : BinaryTree Ann Tok) :
    tree.annotateByBoundary.tokens = tree.tokens := by
  induction tree with
  | token value => rfl
  | node annotation left right ihLeft ihRight =>
      rw [BinaryTree.annotateByBoundary, binaryTokens_node, binaryTokens_node, ihLeft, ihRight]

/-- Endpoint specialization: annotating by the total per-node boundary and wrapping
each annotation in `some` recovers the re-annotation that computes the partial
`boundary?` of each node's full left/right yields. -/
theorem binaryAnnotateByBoundary_eq_reannotate (tree : BinaryTree Ann Tok) :
    tree.annotateByBoundary.mapAnnotation some = tree.reannotate TokenTree.boundary? := by
  induction tree with
  | token value => rfl
  | node annotation left right ihLeft ihRight =>
      rw [BinaryTree.annotateByBoundary, BinaryTree.mapAnnotation, BinaryTree.reannotate,
        subtrees_boundary?_eq, ihLeft, ihRight]

/-! ## Byte denotation splits at binary internal nodes -/

theorem binaryDenote_node (R : Family Tok) (annotation : Ann) (left right : BinaryTree Ann Tok)
    {bytes : Bytes} :
    (BinaryTree.node annotation left right).denote R bytes ↔
      ∃ bl br, left.denote R bl ∧ right.denote R br ∧ bytes = bl ++ br := by
  unfold BinaryTree.denote
  exact Tokenization.denote_append (binaryTokens_node annotation left right)

theorem naryDenote_empty_node (R : Family Tok) (annotation : Ann) {bytes : Bytes} :
    (NaryTree.node annotation []).denote R bytes ↔ bytes = [] := by
  show Tokenization.lift R ([] : List Tok) bytes ↔ bytes = []
  exact Tokenization.lift_nil

end Silmaril.Proofs.Formats.TokenTree
