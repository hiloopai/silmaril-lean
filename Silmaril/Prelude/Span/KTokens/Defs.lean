module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.Span.ExtentShape.Defs
public import Silmaril.Prelude.Tokens.Defs

/-! Adapters for the left-packed `KTokens` sequence. Span boundaries are token indices in
`[0, source.size)`. Checks use the source's cached token count. -/

@[expose] public section

namespace Silmaril.KTokens

open Silmaril.ChunkSeq.Balanced

universe u
variable {τ : Type u}

/-- Slice the half-open token window when it fits within the source's cached size. -/
def sliceSpan? (source : KTokens τ) (span : Span) : Option (KTokens τ) :=
  if span.Fits source.size then some (source.slice span.start span.length) else none

/-- Erase payloads and retain the binary tree shape. The shape records which left and right
child subtrees are present but carries no token values, cached sizes, or offsets. -/
def observeShape : Tree τ → Span.ExtentShape
  | .empty => .empty
  | .node _ l _ r => .node (observeShape l) (observeShape r)

end Silmaril.KTokens
