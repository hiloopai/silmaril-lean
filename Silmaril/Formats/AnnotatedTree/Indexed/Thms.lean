module

public import Silmaril.Formats.AnnotatedTree.Indexed.Defs
import Silmaril.Proofs.Formats.AnnotatedTree.Indexed

public section

/-!
# Theorems for annotation-indexed annotated trees

Public interface of the `Indexed` submodule. Proofs live in
`Silmaril.Proofs.Formats.AnnotatedTree.Indexed`; this header restates the
results and points at them.
-/

namespace Silmaril.Formats.AnnotatedTree.Indexed

open Silmaril.Formats.AnnotatedTree

universe u v

variable {Ann : Type u} {Tok : Type v} {arity : Ann → Nat}

namespace ATree

/-- The token count equals the length of the token list. -/
theorem tokenCount_eq_tokens_length (t : ATree arity Tok) :
    t.tokenCount = t.tokens.length :=
  Proofs.Formats.AnnotatedTree.Indexed.tokenCount_eq_tokens_length t

/-- The `NaryTree` embedding preserves the tokens, child order and all. -/
@[simp] theorem toNary_tokens (t : ATree arity Tok) : t.toNary.tokens = t.tokens :=
  Proofs.Formats.AnnotatedTree.Indexed.toNary_tokens t

/-- The `NaryTree` embedding preserves the token count. -/
@[simp] theorem toNary_tokenCount (t : ATree arity Tok) :
    t.toNary.tokenCount = t.tokenCount :=
  Proofs.Formats.AnnotatedTree.Indexed.toNary_tokenCount t

/-- The `NaryTree` embedding preserves the root annotation and its arity; a
zero-arity node stays `some (a, 0)`, a token leaf stays `none`. -/
@[simp] theorem toNary_annotationArity (t : ATree arity Tok) :
    t.toNary.annotationArity = t.annotationArity :=
  Proofs.Formats.AnnotatedTree.Indexed.toNary_annotationArity t

/-- Rebuilding an embedded tree recovers it exactly. -/
@[simp] theorem ofNary?_toNary (t : ATree arity Tok) : ofNary? t.toNary = some t :=
  Proofs.Formats.AnnotatedTree.Indexed.ofNary?_toNary t

end ATree

/-- The checked inverse is a genuine partial inverse: whenever it succeeds, its
result embeds back to the original `NaryTree`, so `ofNary?` only ever accepts
arity-valid trees. -/
theorem toNary_of_ofNary? {n : NaryTree Ann Tok} {t : ATree arity Tok}
    (h : ofNary? n = some t) : t.toNary = n :=
  Proofs.Formats.AnnotatedTree.Indexed.toNary_of_ofNary? n t h

/-- `ofNary?` succeeds with `t` exactly on the embedding of `t`. -/
theorem ofNary?_eq_some_iff {n : NaryTree Ann Tok} {t : ATree arity Tok} :
    ofNary? n = some t ↔ t.toNary = n :=
  ⟨Proofs.Formats.AnnotatedTree.Indexed.toNary_of_ofNary? n t,
    fun h => h ▸ ATree.ofNary?_toNary t⟩

namespace ATree

/-- The split presentation is a left inverse of `SplitTree.toATree`: converting an
`ATree` to its split form and back is the identity. -/
@[simp] theorem toATree_toSplit (t : ATree arity Tok) : t.toSplit.toATree = t :=
  Proofs.Formats.AnnotatedTree.Indexed.toATree_toSplit t

/-- The split presentation preserves the tokens. -/
@[simp] theorem toSplit_tokens (t : ATree arity Tok) : t.toSplit.tokens = t.tokens := by
  show t.toSplit.toATree.tokens = t.tokens
  rw [toATree_toSplit]

/-- The split presentation preserves the token count. -/
@[simp] theorem toSplit_tokenCount (t : ATree arity Tok) :
    t.toSplit.tokenCount = t.tokenCount := by
  show t.toSplit.toATree.tokenCount = t.tokenCount
  rw [toATree_toSplit]

/-- Reading the tokens back out of the tokenless sum embedding recovers them. -/
@[simp] theorem sumYield_toTokenless (t : ATree arity Tok) :
    t.toTokenless.sumYield = t.tokens :=
  Proofs.Formats.AnnotatedTree.Indexed.sumYieldAppend_toTokenless t []

/-- `fromTokenless` is a left inverse of `toTokenless`: the tokenless embedding
loses no structure. -/
@[simp] theorem fromTokenless_toTokenless (t : ATree arity Tok) :
    t.toTokenless.fromTokenless = t :=
  Proofs.Formats.AnnotatedTree.Indexed.fromTokenless_toTokenless t

/-- `fromTokenless` is also a right inverse, so the tokenless embedding is a
bijection onto the tokenless (`Empty`-leaf) trees over the sum annotation. -/
@[simp] theorem toTokenless_fromTokenless
    (s : ATree (withTokenArity (Tok := Tok) arity) Empty) :
    s.fromTokenless.toTokenless = s :=
  Proofs.Formats.AnnotatedTree.Indexed.toTokenless_fromTokenless s

/-- The tokenless embedding is injective. -/
theorem toTokenless_injective :
    Function.Injective (toTokenless (arity := arity) (Tok := Tok)) := fun t₁ t₂ h => by
  rw [← fromTokenless_toTokenless t₁, ← fromTokenless_toTokenless t₂, h]

/-- Sum-yield length coherence: the recovered token sequence has exactly the
original token count. -/
theorem sumYield_toTokenless_length (t : ATree arity Tok) :
    t.toTokenless.sumYield.length = t.tokenCount := by
  rw [sumYield_toTokenless]; exact (tokenCount_eq_tokens_length t).symm

end ATree

namespace SplitTree

/-- The split presentation is a right inverse of `SplitTree.toATree`: converting a
`SplitTree` to an `ATree` and back is the identity. -/
@[simp] theorem toSplit_toATree (s : SplitTree arity Tok) : s.toATree.toSplit = s :=
  Proofs.Formats.AnnotatedTree.Indexed.toSplit_toATree s

/-- Token count coherence for the split presentation. -/
theorem tokenCount_eq_tokens_length (s : SplitTree arity Tok) :
    s.tokenCount = s.tokens.length :=
  ATree.tokenCount_eq_tokens_length s.toATree

end SplitTree

end Silmaril.Formats.AnnotatedTree.Indexed
