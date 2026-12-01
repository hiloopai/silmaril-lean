module

public import Silmaril.Formats.AnnotatedTree.Defs
import Silmaril.Proofs.Formats.AnnotatedTree.Core

public section

namespace Silmaril.Formats.AnnotatedTree

universe u v

variable {Ann : Type u} {Tok : Type v}

namespace NaryTree

theorem tokenCount_eq_tokens_length (tree : NaryTree Ann Tok) :
    tree.tokenCount = tree.tokens.length :=
  Proofs.Formats.AnnotatedTree.naryTokenCount_eq_tokens_length tree

@[simp] theorem toBinary?_toNary (tree : BinaryTree Ann Tok) :
    tree.toNary.toBinary? = some tree :=
  Proofs.Formats.AnnotatedTree.toBinary?_toNary tree

/-- A successful reverse preserves the full tree, including child order and
annotations. Every binary embedding is recovered by the reverse. -/
theorem toBinary?_eq_some_iff {tree : NaryTree Ann Tok} {binary : BinaryTree Ann Tok} :
    tree.toBinary? = some binary ↔ binary.toNary = tree :=
  ⟨Proofs.Formats.AnnotatedTree.toNary_of_toBinary?, fun h => h ▸ toBinary?_toNary binary⟩

end NaryTree

namespace BinaryTree

theorem tokenCount_eq_tokens_length (tree : BinaryTree Ann Tok) :
    tree.tokenCount = tree.tokens.length :=
  Proofs.Formats.AnnotatedTree.binaryTokenCount_eq_tokens_length tree

@[simp] theorem toNary_annotationArity (tree : BinaryTree Ann Tok) :
    tree.toNary.annotationArity = tree.annotationArity := by
  cases tree <;> rfl

@[simp] theorem toNary_tokens (tree : BinaryTree Ann Tok) :
    tree.toNary.tokens = tree.tokens :=
  Proofs.Formats.AnnotatedTree.toNary_tokensAppend tree []

@[simp] theorem toNary_tokenCount (tree : BinaryTree Ann Tok) :
    tree.toNary.tokenCount = tree.tokenCount := by
  rw [NaryTree.tokenCount_eq_tokens_length, tokenCount_eq_tokens_length, toNary_tokens]

end BinaryTree

end Silmaril.Formats.AnnotatedTree
