module

public import Silmaril.Formats.TokenTree.Defs
public import Silmaril.Prelude.Tokens.KernelLike
import Silmaril.Proofs.Formats.TokenTree.Core

public section

namespace Silmaril.Formats

open Silmaril.Formats.AnnotatedTree
open Silmaril.Formats.Tokenization

universe u v w

namespace AnnotatedTree

variable {Ann : Type u} {Ann' : Type w} {Tok : Type v}

namespace BinaryTree

/-- A binary node yields its left subtree's tokens followed by its right subtree's. -/
theorem tokens_node (annotation : Ann) (left right : BinaryTree Ann Tok) :
    (BinaryTree.node annotation left right).tokens = left.tokens ++ right.tokens :=
  Proofs.Formats.TokenTree.binaryTokens_node annotation left right

/-- Token leaves are nonempty: a binary tree always yields at least one token. -/
theorem tokens_ne_nil (tree : BinaryTree Ann Tok) : tree.tokens ≠ [] :=
  Proofs.Formats.TokenTree.binaryTokens_ne_nil tree

@[simp] theorem tokens_head? (tree : BinaryTree Ann Tok) :
    tree.tokens.head? = some tree.firstToken :=
  Proofs.Formats.TokenTree.binaryTokens_head? tree

@[simp] theorem tokens_getLast? (tree : BinaryTree Ann Tok) :
    tree.tokens.getLast? = some tree.lastToken :=
  Proofs.Formats.TokenTree.binaryTokens_getLast? tree

/-- Relabelling annotations preserves the token yield. -/
@[simp] theorem mapAnnotation_tokens (f : Ann → Ann') (tree : BinaryTree Ann Tok) :
    (tree.mapAnnotation f).tokens = tree.tokens :=
  Proofs.Formats.TokenTree.binaryMapAnnotation_tokens f tree

@[simp] theorem mapAnnotation_tokenCount (f : Ann → Ann') (tree : BinaryTree Ann Tok) :
    (tree.mapAnnotation f).tokenCount = tree.tokenCount :=
  Proofs.Formats.TokenTree.binaryMapAnnotation_tokenCount f tree

/-- Relabelling commutes with the ordered-pair embedding: the shape is preserved. -/
theorem mapAnnotation_toNary (f : Ann → Ann') (tree : BinaryTree Ann Tok) :
    (tree.mapAnnotation f).toNary = tree.toNary.mapAnnotation f :=
  Proofs.Formats.TokenTree.binaryMapAnnotation_toNary f tree

/-- The trivial (one-point) annotation preserves the token yield. -/
@[simp] theorem trivialAnnotation_tokens (tree : BinaryTree Ann Tok) :
    tree.trivialAnnotation.tokens = tree.tokens :=
  Proofs.Formats.TokenTree.binaryMapAnnotation_tokens _ tree

/-- Each internal node is re-annotated from the full left and right token yields it spans. -/
theorem reannotate_node (f : List Tok → List Tok → Ann') (annotation : Ann)
    (left right : BinaryTree Ann Tok) :
    (BinaryTree.node annotation left right).reannotate f =
      BinaryTree.node (f left.tokens right.tokens) (left.reannotate f) (right.reannotate f) :=
  rfl

/-- Re-annotating from yields preserves the token yield. -/
@[simp] theorem reannotate_tokens (f : List Tok → List Tok → Ann') (tree : BinaryTree Ann Tok) :
    (tree.reannotate f).tokens = tree.tokens :=
  Proofs.Formats.TokenTree.binaryReannotate_tokens f tree

/-- The boundary endpoint re-annotation preserves the token yield. -/
@[simp] theorem annotateByBoundary_tokens (tree : BinaryTree Ann Tok) :
    tree.annotateByBoundary.tokens = tree.tokens :=
  Proofs.Formats.TokenTree.binaryAnnotateByBoundary_tokens tree

/-- Endpoint specialization: the total per-node boundary annotation, wrapped in `some`,
is exactly the re-annotation that takes the partial `boundary?` of each node's yields. -/
theorem annotateByBoundary_eq_reannotate (tree : BinaryTree Ann Tok) :
    tree.annotateByBoundary.mapAnnotation some = tree.reannotate TokenTree.boundary? :=
  Proofs.Formats.TokenTree.binaryAnnotateByBoundary_eq_reannotate tree

/-- Byte denotation splits at a binary internal node into left then right. -/
theorem denote_node (R : Family Tok) (annotation : Ann) (left right : BinaryTree Ann Tok)
    {bytes : Bytes} :
    (BinaryTree.node annotation left right).denote R bytes ↔
      ∃ bl br, left.denote R bl ∧ right.denote R br ∧ bytes = bl ++ br :=
  Proofs.Formats.TokenTree.binaryDenote_node R annotation left right

end BinaryTree

namespace NaryTree

/-- Relabelling annotations preserves the token yield. -/
@[simp] theorem mapAnnotation_tokens (f : Ann → Ann') (tree : NaryTree Ann Tok) :
    (tree.mapAnnotation f).tokens = tree.tokens :=
  Proofs.Formats.TokenTree.naryMapAnnotation_tokens f tree

@[simp] theorem mapAnnotation_tokenCount (f : Ann → Ann') (tree : NaryTree Ann Tok) :
    (tree.mapAnnotation f).tokenCount = tree.tokenCount :=
  Proofs.Formats.TokenTree.naryMapAnnotation_tokenCount f tree

/-- The trivial (one-point) annotation preserves the token yield. -/
@[simp] theorem trivialAnnotation_tokens (tree : NaryTree Ann Tok) :
    tree.trivialAnnotation.tokens = tree.tokens :=
  Proofs.Formats.TokenTree.naryMapAnnotation_tokens _ tree

/-- A zero-arity annotated node yields nothing, so its denotation is the empty byte string.
This is the partial case: n-ary yields can be empty, unlike binary yields. -/
theorem denote_empty_node (R : Family Tok) (annotation : Ann) {bytes : Bytes} :
    (NaryTree.node annotation []).denote R bytes ↔ bytes = [] :=
  Proofs.Formats.TokenTree.naryDenote_empty_node R annotation

end NaryTree

end AnnotatedTree

/-! ## Projection yields -/

namespace AnnotatedTokenTreeLike

variable {Ann : Type u} {Tok : Type v}

/-- A binary tree projects to its own left-to-right token yield. -/
@[simp] theorem yield_binaryTree (tree : BinaryTree Ann Tok) :
    AnnotatedTokenTreeLike.yield tree = tree.tokens :=
  BinaryTree.toNary_tokens tree

/-- An n-ary tree projects to its own left-to-right token yield. -/
@[simp] theorem yield_naryTree (tree : NaryTree Ann Tok) :
    AnnotatedTokenTreeLike.yield tree = tree.tokens := rfl

/-- The generic projection denotation agrees with the concrete binary denotation. -/
theorem denote_binaryTree (R : Family Tok) (tree : BinaryTree Ann Tok) :
    AnnotatedTokenTreeLike.denote R tree = tree.denote R := by
  show Tokenization.denote R (AnnotatedTokenTreeLike.yield tree) = Tokenization.denote R tree.tokens
  rw [AnnotatedTokenTreeLike.yield_binaryTree]

/-- The generic projection denotation agrees with the concrete n-ary denotation. -/
theorem denote_naryTree (R : Family Tok) (tree : NaryTree Ann Tok) :
    AnnotatedTokenTreeLike.denote R tree = tree.denote R := rfl

end AnnotatedTokenTreeLike

/-! ## Boundary abstractions -/

namespace TokenTree

variable {Tok : Type v}

/-- The optional boundary pair is `some (a, b)` exactly when `a` ends the left yield
and `b` begins the right yield. -/
theorem boundary?_eq_some_iff {left right : List Tok} {a b : Tok} :
    boundary? left right = some (a, b) ↔ IsBoundary left right a b :=
  Proofs.Formats.TokenTree.boundary?_eq_some_iff

/-- A boundary exists exactly when neither yield is empty; empty yields get no fallback. -/
theorem boundary?_isSome_iff {left right : List Tok} :
    (boundary? left right).isSome ↔ left ≠ [] ∧ right ≠ [] :=
  Proofs.Formats.TokenTree.boundary?_isSome_iff

end TokenTree

/-! ## Boundary at a binary internal node (endpoint adapter) -/

namespace AnnotatedTree.BinaryTree

variable {Ann : Type u} {Tok : Type v}

/-- Endpoint adapter: the two subtrees of a binary node stand in the boundary relation
over their yields, with the left subtree's last token meeting the right subtree's first. -/
theorem subtrees_isBoundary (left right : BinaryTree Ann Tok) :
    TokenTree.IsBoundary left.tokens right.tokens left.lastToken right.firstToken :=
  Proofs.Formats.TokenTree.subtrees_isBoundary left right

/-- Endpoint adapter: the partial boundary of a node's subtree yields is total, and equals
the node boundary pair. -/
theorem subtrees_boundary?_eq (left right : BinaryTree Ann Tok) :
    TokenTree.boundary? left.tokens right.tokens = some (BinaryTree.nodeBoundary left right) :=
  Proofs.Formats.TokenTree.subtrees_boundary?_eq left right

end AnnotatedTree.BinaryTree

/-! ## Kernel-token denotation through the direct projection -/

namespace KTokens

open Silmaril

/-- Byte denotation splits across a kernel-token append, reusing the sequence append law. -/
theorem denote_append {τ : Type v} (R : Family τ) (left right : KTokens τ) {bytes : Bytes} :
    Tokenization.denote R (left ++ right) bytes ↔
      ∃ l r, Tokenization.denote R left l ∧ Tokenization.denote R right r ∧ bytes = l ++ r :=
  Tokenization.denote_append (Silmaril.KTokens.toTokenList_append left right)

end KTokens

end Silmaril.Formats
