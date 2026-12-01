module

public import Silmaril.Prelude.Span.Defs
public import Silmaril.Prelude.Bytes.Defs

/-! Adapters for the existing binary `KBytes` tree. Checks use the source's cached length.
The byte-level contracts require a source with well-formed caches. -/

@[expose] public section

namespace Silmaril.KBytes

/-- Slice the half-open window when it fits the source's cached length. -/
def sliceSpan? (source : KBytes) (span : Span.Absolute) : Option KBytes :=
  if span.Fits source.len then some (source.slice span.start span.length) else none

/-- Read the half-open window as a little-endian natural number. -/
def readSpanLE? (source : KBytes) (span : Span.Absolute) : Option Nat :=
  source.readLE span.start span.length

/-- The binary shape and the length of each leaf. The lengths determine a contiguous
left-to-right partition once a start is supplied. Zero-length leaves are retained. -/
inductive SpanLayout where
  | leaf (length : Nat)
  | node (left right : SpanLayout)

namespace SpanLayout

def length : SpanLayout → Nat
  | .leaf n => n
  | .node left right => left.length + right.length

def spanAt (layout : SpanLayout) (start : Nat) : Span.Absolute :=
  ⟨start, layout.length⟩

/-- Rebuild the recorded shape using a window of the supplied source. Leaves hold
the little-endian values of their consecutive subwindows, and node caches are recomputed. -/
def reconstruct (layout : SpanLayout) (source : KBytes) (start : Nat) : Option KBytes :=
  if (layout.spanAt start).Fits source.len then some (go source layout start) else none
where
  go (source : KBytes) : SpanLayout → Nat → KBytes
    | .leaf n, start => KBytes.leaf n (source.read start n)
    | .node left right, start =>
      go source left start ++ go source right (start + left.length)

end SpanLayout

/-- Erase the payload and node caches while retaining shape and leaf boundaries. -/
def eraseSpanLayout : KBytes → SpanLayout
  | .leaf n _ => .leaf n
  | .node _ left right => .node left.eraseSpanLayout right.eraseSpanLayout

end Silmaril.KBytes
