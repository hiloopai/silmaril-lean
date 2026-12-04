module

public import Mathlib.Init

/-! # Recognising and choosing an unreachable status

An interface only: a type of execution statuses (or results) may say which of its values mean
"this point is unreachable", and may choose one such value.

* `RecognizesUnreachable α` gives `IsUnreachable : α → Prop`.
* `HasUnreachable α` chooses `HasUnreachable.unreachable : α` with
  `HasUnreachable.unreachable_isUnreachable`. The field is not exported. Other unreachable values
  may exist: no uniqueness is required.

No instance is declared: carriers attach their own. Nothing here relates unreachability to
undefined behaviour, divergence, poison, an order (no `⊥`/`⊤` reading) or any other status, and
nothing propagates it. A type may carry this alongside `RecognizesUB`, `RecognizesPoison` or
`RecognizesUninit` with no stated relation between them.
-/

@[expose] public section

namespace Silmaril

universe u

/-- Which values mean that the point is unreachable. -/
class RecognizesUnreachable (α : Type u) where
  /-- The value is an unreachable status. -/
  IsUnreachable : α → Prop

export RecognizesUnreachable (IsUnreachable)

/-- A chosen unreachable value. Only that it is recognised as unreachable is required; other
unreachable values may exist. The field is not exported. -/
class HasUnreachable (α : Type u) [RecognizesUnreachable α] where
  /-- The chosen unreachable value. -/
  unreachable : α
  /-- The chosen value is recognised as unreachable. -/
  unreachable_isUnreachable : IsUnreachable unreachable

end Silmaril
