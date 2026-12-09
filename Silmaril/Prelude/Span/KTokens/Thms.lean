module

public import Silmaril.Prelude.Span.KTokens.Defs
public import Silmaril.Prelude.Tokens.Thms
import Silmaril.Prelude.Span.ExtentShape.Thms
import Silmaril.Proofs.Prelude.Span.KTokens

@[expose] public section
namespace Silmaril.KTokens

open Silmaril.ChunkSeq.Balanced Silmaril.Span

universe u
variable {τ : Type u}

-- ============================================================
-- Success / rejection denotation for sliceSpan?
-- ============================================================

/-- `sliceSpan?` succeeds exactly when the span fits the token count. -/
theorem sliceSpan?_eq_some_iff {source result : KTokens τ} {span : Span} :
    source.sliceSpan? span = some result ↔
      span.Fits source.size ∧ result = source.slice span.start span.length :=
  Proofs.Prelude.Span.KTokens.slice_eq_some_iff

theorem sliceSpan?_eq_none_iff {source : KTokens τ} {span : Span} :
    source.sliceSpan? span = none ↔ ¬ span.Fits source.size := by
  unfold sliceSpan?
  split <;> simp_all

-- ============================================================
-- List denotation: the slice as a sublist
-- ============================================================

/-- A successful slice produces the matching sublist of the source's tokens. -/
theorem sliceSpan?_spec {source result : KTokens τ} {span : Span}
    (h : source.sliceSpan? span = some result) :
    result.size = span.length ∧
      result.toList = (source.toList.drop span.start).take span.length :=
  Proofs.Prelude.Span.KTokens.slice_spec h

-- ============================================================
-- Count commutation: size of slice equals span length
-- ============================================================

theorem size_sliceSpan? {source result : KTokens τ} {span : Span}
    (h : source.sliceSpan? span = some result) : result.size = span.length :=
  (sliceSpan?_spec h).1

-- ============================================================
-- Index commutation: get? on slice equals get? on source
-- ============================================================

theorem get?_sliceSpan? {source result : KTokens τ} {span : Span}
    (h : source.sliceSpan? span = some result) (index : Nat) :
    result.get? index =
      if index < span.length then source.get? (span.start + index) else none := by
  obtain ⟨_, rfl⟩ := sliceSpan?_eq_some_iff.mp h
  simp [get?_slice]

-- ============================================================
-- Order projection: toList of slice equals sublist of source
-- ============================================================

theorem toList_sliceSpan? {source result : KTokens τ} {span : Span}
    (h : source.sliceSpan? span = some result) :
    result.toList = (source.toList.drop span.start).take span.length :=
  (sliceSpan?_spec h).2

-- ============================================================
-- Order-to-slot: ExtentShape of a KTokens is canonical
-- ============================================================

@[simp] theorem observeShape_empty : observeShape (.empty : ChunkSeq.Balanced.Tree τ) = .empty := rfl

@[simp] theorem observeShape_node (n : Nat) (l : ChunkSeq.Balanced.Tree τ) (v : τ)
    (r : ChunkSeq.Balanced.Tree τ) :
    observeShape (.node n l v r) = .node (observeShape l) (observeShape r) := rfl

/-- The tree shape of a `KTokens` token sequence equals the canonical left-packed extent
shape for the same token count. Middle slots correspond to in-order token positions:
slot `i` holds the token at logical index `i`. -/
theorem shape_eq_canonical (tokens : KTokens τ) :
    observeShape tokens.val = Span.ExtentShape.canonical .left tokens.size :=
  Proofs.Prelude.Span.KTokens.shape_eq_canonical tokens

/-- Middle-slot ordinals in the canonical extent shape are the consecutive token indices
`0, 1, …, size - 1` in left-to-right order. -/
theorem middle_ordinals_eq (tokens : KTokens τ) :
    (observeShape tokens.val).inOrder (fun _ => []) (fun i => [i]) 0 =
      List.range' 0 tokens.size := by
  rw [shape_eq_canonical, Span.ExtentShape.middle_ordinals, Span.ExtentShape.size_canonical]

end Silmaril.KTokens
